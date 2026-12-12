# A finite rational filling test for any four-ended tangle

Fix a two-string tangle \(X\) in a ball, with no closed components.
A filling glues a rational tangle to it, up to unframed isotopy
relative to the four endpoints. We count rational slopes, even when
the resulting knots are isotopic.

**Filling theorem (paper proof).** At most two rational fillings can
give knots with Jones polynomial one, with the following exception.
After boundary operations, the bracket of \(X\) is a signed monomial
times the horizontal matching. In that case *every* determinant-one
filling has Jones polynomial one. There is a direct procedure for
finding the at most two candidates from the bracket of \(X\).

**Closure theorem.** Arbitrarily many pieces passing the
[positive test](#a-test-for-new-pieces-in-the-tree-induction)
below can be used alongside rational tangles in the
[arborescent detection theorem](jones-arborescent-curvature.md).
We give an example with a six-crossing checkerboard graph. The test
only needs two Taylor coefficients beyond the classical column.

The [vanishing jet construction](jones-vanishing-jets.md) uses the
same filling formula with a negative-index piece. It produces every
possible determinant-one curvature and cancels any fixed finite jet
at minus one by connected sums.

## Normalizing the filling line

Use the [bracket coordinates and pairing](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one)
with \(A=e^{(i\pi+h)/4}\), \(s=2\sinh(h/2)\) and \(t=A^{-4}=-e^{-h}\).
Write the column as \(x=(a,b)\) for bracket \((a,ib)\) up to phase.

Here is why these coordinates work for arbitrary tangle diagrams.
The two raw bracket entries have exponents confined respectively to
\(e,e+2\bmod4\) for some integer \(e\). Switch a single smoothing
in a state. The crossing weight changes exponent by two modulo four.
If the boundary matching is preserved, the number of internal circles
changes by one, contributing another two. If the matching changes,
the number of internal circles stays fixed. These alternatives follow
by following the two smoothed arcs in the planar state. All states
are connected by such switches. Thus, after removing \(A^e\),
\(a\) and \(e^{-h/2}b\) are integer Laurent polynomials in \(e^h\).
In particular \(x_0\) is integral and the Taylor coefficients are real.

The parity rule for matchings persists. At \(h=0\) reduce \(e^h\) to
1 and coefficients modulo two. Equivalently send \(A\) to 1 in
characteristic two, so the loop value is zero. Crossing changes do
not affect this specialization. By crossing changes a tangle with
given pairing can be made the simple representative of that pairing
and any closed components unlinked. For instance traverse the arcs
in a fixed order, making first encounters overpasses to obtain a
descending diagram. The two planar matchings give \((1,0),(0,1)\)
and the crossing gives \((1,1)\). A closed component gives zero.
Thus, as before, odd determinant ensures that a filling is a knot.

If \(x_0\) is not primitive, no integral partner has \(P_0=\pm1\).
Otherwise take a word of boundary operations sending \(x_0\) to
\((1,0)\), and transfer the inverse operations across the sphere.
They biject rational fillings. Fix this normalization and write
\[
 a=1+a_1s+a_2s^2+\cdots,\qquad b=m s+b_2s^2+\cdots .
\]
Then \(2m=f(X)+1\). In particular \(m\) is independent of the
normalizing word. It is integral by the Laurent description above,
since \(b_0=0\). Common phases with constant term one leave \(m\)
and \(a_1m-b_2\) unchanged.

Now the rational fillings of determinant one are exactly the slopes
\(1/n\), \(n\in\mathbb Z\), with \(n=0\) denoting infinity.
Their columns at zero are \((n,1)\) up to sign. Use the representative
\[
 y_n=-ST^{-n}e_1=\left(\frac{e^{nh/2}-e^{-nh/2}}s,\ e^{nh/2}\right).
\]
Its numerator closure is an unknot with \(P(e_1,y_n)=e^{-nh/2}\).
Let \(K_n\) denote the filling. The exact quotient of the two brackets
is
\[
 G_n=\frac{P(x,y_n)}{P(e_1,y_n)}
     =a+sb+(1+s^2)b\,\frac{e^{nh}-1}{s}.                    \tag{1}
\]
It has constant term one. Its modulus on the unit arc is that of
\(V_{K_n}\), and it differs from \(V_{K_n}\) by a phase monomial.
Indeed each boundary normalization uses only a phase monomial and
the writhe correction is one as well.

## The quadratic and the exception

Expand \((e^{nh}-1)/s=n+n^2s/2+O(s^2)\). Taking the second-order
coefficient of the squared modulus in (1) gives
\[
 \boxed{\quad \kappa(K_n)=
 a_1^2-2(a_2+m)+2(a_1m-b_2)n+m(m-1)n^2 .\quad}             \tag{2}
\]
The leading coefficient is nonnegative. It is strictly positive
unless \(m=0,1\). We will see below that \(12\mid m\), ruling out 1.
For \(m\ne0\) just take the integer roots of (2) to get at most two
candidates. Test the actual Jones polynomial on each.

For \(m=0\), a unit Jones filling requires \(G_n=e^{a_1 h}\).
Indeed it must be a monomial phase with value one at zero, and
its linear coefficient in \(h\) is \(a_1\) for every \(n\).
If \(b\ne0\), take \(r=\operatorname{ord}_{h=0} b\ge2\) and
\(\gamma=[h^r]b\ne0\). Equation (1) determines at most one candidate
\[
            n=\frac{[h^r](e^{a_1h}-a-sb)}{\gamma}.
\]
This handles even an identically zero quadratic. If \(b=0\), the
condition reduces to \(a=e^{a_1h}\). By the Laurent description this
is a monomial, and the original bracket is therefore a signed
monomial times the horizontal matching in these coordinates.
Conversely in this case every \(G_n\) is a monomial. The normalized
Jones polynomial of a knot that is a monomial is one, by \(V(1)=1\)
and \(V'(1)=0\). This proves the claimed exception. It does not settle
whether a nonrational tangle can realize such a bracket, the issue in
the [two-probe reduction](tangle-equation-reduction.md).

## The index is a multiple of twelve

For a knot of determinant one,
\[
 V(-1)=1,\qquad
 (t-1)^2(t^2+t+1)(t+1)(t^2+1)(t^2-t+1)\mid V(t)-1.          \tag{3}
\]
To see this use the classical Jones and Lickorish–Millett special
values, as collected in
[Stoimenow, Proposition 3.2 and the preceding paragraph](https://arxiv.org/pdf/math/0405076#page=3).
The first two factors divide for any knot. In particular
\(V(-1)\equiv1\bmod4\), which forces \(+1\) here and supplies \(t+1\).
At \(i\) the value is \(\pm1\). The value \(-1\) is impossible
since \((i-1)^2(i+1)\) has norm 8 and cannot divide \(-2\) in
\(\mathbb Z[i]\). At a primitive sixth root \(\omega\) the value
is \(\pm1\) since \(3\nmid V(-1)\). Again \(-1\) is impossible
since \(\omega+1\) has norm 3. This gives both remaining factors,
which combine by coprimality over the rationals and monicity.

It follows that \(24\mid V'(-1)\) by differentiating (3).
For a fixed parity of \(n\), the phase relating \(G_n\) to
\(V_{K_n}\) is independent of \(n\). To check this, compare the
diagrams for \(X\) and the horizontal tangle filled by the same
\(y_n\). The two tangles have the same actual endpoint pairing by
the parity rule. Orient the filling strands identically in both
knots. All writhe contributions in \(y_n\) cancel in the ratio.
The relative orientations in \(X\) depend only on the matching
of \(y_n\), hence only on the parity of \(n\). The remaining phase
from the chosen representative of \(x\) is fixed as well.
Since \(dt/dh=1\) at zero, (1) gives
\[
        V_{K_{n+2}}'(-1)-V_{K_n}'(-1)=2m .
\]
Thus \(12\mid m\). In particular any nonconstant quadratic in (2)
has leading coefficient at least 132. When \(m\ne0\), one can
alternatively find at most one candidate per parity by setting the
affine derivative above to zero.

## A test for new pieces in the tree induction

Allow a new tangle \(X\) as a leaf if its classical column is primitive,
\(m\ge12\), and the minimum of (2) over **integers** is at least 48.
It suffices to check the floor and ceiling of the real vertex.
Any choice of boundary coordinates gives the same test, since the
fillings are merely reindexed and \(f\) is invariant. Mirrors also
work, by mirroring all fillings and using (2) or the formula for \(f\).

The [arborescent proof](jones-arborescent-curvature.md#induction-on-additions)
continues to give \(D=1\Rightarrow K\) unknotted or \(\kappa\ge48\)
with any number of such new leaves. Here are all changes to the induction.

* Count sums as before. At zero sums a new leaf is handled by its
  filling minimum.
* In the sign induction treat a new leaf as a nontrivial subtree
  even though it has zero sums. Its bound \(f\ge23\) is part of the
  test. The reduced condition applies only to original rational leaves.
* When a proper filling \(C\) is grouped with one child to cut off
  a nontrivial other child, that other child could have zero sums.
  To ensure strict decrease, use the number of sums **plus the number
  of new leaves** as complexity. Either child treated as nontrivial
  now has positive complexity. A single new leaf with rational filling
  is a direct base case. The integral and infinity reductions also
  decrease complexity as before.

All estimates at a cut and the remaining three-rational base are
unchanged. A nonprimitive piece can just be excluded from a
determinant-one diagram, since the integral exterior column pairs
with it to give a multiple of its content.

## An example with a diagonal

Take the plane square with cyclic vertices \(0,2,1,3\), diagonal
\(2\!-\!3\) and the edge \(0\!-\!2\) doubled alongside itself.
Use its alternating checkerboard tangle with poles \(0,1\) on the
left and right. More explicitly, thicken the vertices to black disks,
with the two poles meeting the boundary in intervals. Replace each
edge by a crossing of the disk boundaries with the \(A^{-1}\)-smoothing
joining the two black disks. This specifies all six crossings.
The graph remains a Wheatstone bridge after merging parallel edges,
so it does not reduce by series and parallel edge operations alone.

For a subset of \(j\) joined edges let \(c\) be the number of
components including isolated vertices and let \(e\) be 0 if the
poles are connected, 1 otherwise. Its contribution to raw coordinate
\(e\), numbered from zero, is
\[
             A^{6-2j}\delta^{\,2c-4+j-1-e}.
\]
Indeed the planar thickening has \(2c-4+j\) boundary circles by
Euler characteristic. The boundary intervals open one or two of them
according to connectivity of the poles.

Summing gives the following triples of coefficients at orders \(0,1,2\)
in \(s\) for the phase-adjusted coordinates \((a,b)\).
\[
      (13,-11,27/2),\qquad (11,11/2,67/8).
\]
To normalize, rotate then add 1, rotate then add \(-5\), rotate then
add 2. At zero the successive columns up to sign are
\((11,-2),(-2,-1),(-1,0)\).
Using the raw bracket moves and removing a final common minus sign
gives
\[
                (1,21,-15/2),\qquad (0,48,48).
\]
Thus \(m=48\) and
\[
              \kappa(K_n)=360+1920n+2256n^2\ge360
                          \quad(n\in\mathbb Z).
\]
The inequality follows from \(n^2\ge|n|\). The piece passes the test.
As a check, pairing the normalized piece with its quarter turn gives
\(D=1\) and \(\kappa=360+360+2\cdot48^2=5328\) by the cut formula.

[The exact bracket script](../scripts/tangle-second-order.py) checks
the two expansions by the 64 smoothing states above, three sample
fillings and the gluing of two copies. [The Lean module](../Proofs/TangleFillings.lean)
checks (2) directly from the paired jets given the rational identities
\(f(y_n)=-1,\ \kappa(P(e_1,y_n))=0\). It also checks the lattice
minimum inequality and the numerical lower bound for this example.
The classification of possible fillings, divisibility argument and
closure theorem are paper proofs. The example uses only the explicit
diagram and makes no claim about the classification of all its isotopic
representatives.
