# Repeating the same braid in every gap at periods two and three

Fix any three-string tangle \(T\) without closed components. Put the
**same** three-braid \(G\) after each copy of \(T\), then close
cyclically. Write \(D_n(G)\) for this closure of \(n\) copies of the
completed piece. We seek all \(G\) giving knots with Jones polynomial
one. The braid is repeated too, which changes the calculation from
[one closing braid on a power](jones-singular-powers.md).

Assume the three-through coefficient \(a\) is **nonzero** over the
Laurent ring. The [three-intersection theorem](jones-periodic-three-weight.md)
excludes all \(n\ge4\). Here is a result for the two remaining
periods. In particular it addresses the formal scalar examples at
the end of that theorem.

**Theorem (paper proof).** For \(p=2,3\) the complete set of braids
giving Jones one at \(n=p\) is effectively a finite union of points
and lines in the three integer coordinates below. No line can occur
unless one of the following holds.

* The tangle matrix intertwines the two end crossings, \(M R=L M\).
  The line direction is \((1,-1,0)\). For a **rational tangle**,
  this matrix identity by itself would disprove Jones detection,
  under just \(a\ne0,\ a(1)=0,\ M(1)=E_{11}\) in our coordinates.
  This implication does not require checking any lift.
* The normalized single-copy trace is 1 all along the line and
  the determinant is \(S\alpha^p/p\), where \(\alpha\) is the
  normalized through coefficient after completion. For a tangle
  with the **mirror pairing of a matching**, this is impossible at
  period three. At period two the only directions that can remain
  are \((6,0,-1)\) and \((0,6,-1)\), up to scale, and
  \(1-2Saa^*/(S+1)\) must be a square in \(\mathbb Q(S)\).

Thus for rational tangles at period three, either there are only
finitely many solutions, or one already has a separate construction
of counterexamples. More precisely, for either period there are
at most \(8\binom{(p+1)^2+1}{2}^3\) isolated points outside the
lines. These are bounds on braids. No tangle realizing a counterexample
is asserted. The argument for the second alternative uses a cubic
equation over the rational function field.

## Coordinates and algorithm

Use \(y=-t,\ S=-y-y^{-1},\ z=-y^3\) and
\[
  L=\begin{pmatrix}y&1\\0&1\end{pmatrix},\qquad
  R=\begin{pmatrix}1&0\\-y&y\end{pmatrix},\qquad Z=(LR)^3=z I .
\]
A positive crossing has through coefficient 1 with its phase
removed. The [determinant obstruction](jones-periodic-three-determinant.md)
forces \(a(1)=0\), so the tangle has one through string in its
endpoint pairing, and its two-dimensional matrix has determinant
zero at 1. In fact the completed matrix must have trace of magnitude
one there, so the entries before completion must have gcd one there.

Use the [single-copy normalization](jones-singular-powers.md#coordinates-and-the-five-terms).
Apply fixed braids \(U,V\) on the two sides so that \(M(1)=E_{11}\),
where \(E_{11}\) is the upper left matrix unit. Remove the common
Laurent phase so that \(\operatorname{tr}M+Sa\) is the normalized
Jones polynomial of the closure in these coordinates. To see the
sign, the value at \(y=1\) is 1, and a knot with determinant one
has signed Jones evaluation \(+1\) there. The exponent is fixed
by the derivative at \(y=-1\). This normalization allows distinct
left and right operations since the braid in **every** gap is free.

As in the [completion proof](jones-zero-through-closures.md#reduction-to-one-entry-at-minus-one),
the remaining choices have matrix order \(V R^i L^j Z^h U\) in
the original coordinates. The normalized tangle has the pairing
with an output cap at 12 and input cap at 23. Thus all these
closures are knots, including the repetitions, with winding one.
The free powers on each cap join opposite orientations, and the
central twist has mixed orientations. **Internal orientations
can change when either power is odd.** For \(u,v\in\{0,1\}\) put
\[
 F_{uv}=\operatorname{tr}(M R^u L^v)+Sa,\qquad
 e_{uv}=-F_{uv}'(-1)/F_{uv}(-1)-u-v .
\]
The four numbers need not agree. Use \(e=e_{i\bmod 2,j\bmod 2}\).
Increasing either power by two preserves all the strand orientations
inside the tangle, and just adds two opposite-orientation crossings,
so increases the required exponent by two. The central twist
contributes the mixed phase \(z^{-h}\) cancelling its matrix
scalar. The derivative gives the exponent on each initial parity
choice, and evaluation at \(y=1\) fixes the sign. Thus cutting
within the gap gives the completed blocks
\[
      \alpha=y^{-i-j-e} z^{-h} a,\qquad
      N=y^{-i-j-e} L^j M R^i,\qquad
      b=\operatorname{tr}N,\qquad c=\det N=y^{-i-j-2e}\det M .      \tag{1}
\]
In particular \(N(1)=E_{11}\) still. Composing copies repeats
the normalizing factor since the orientations at the seam agree.

Test
\[
   P_p(b,c)+S\alpha^p=1,\qquad
   P_2=b^2-2c,\quad P_3=b^3-3bc.                                  \tag{2}
\]
A hit requires \(c\ne0\), since otherwise at an end where \(\alpha\)
grows the degree of \(1-S\alpha^p\) would be 1 modulo \(p\).
Also \(p\mid a\) by [prime reduction](jones-periodic-three-weight.md#start-with-one-prime).
On each parity choice absorb \(y^{-e}\) into **both** \(M,a\).
With \(g=y-1,\ d=y^2-y+1\), write \(M=\left(\begin{smallmatrix}m&u\\v&w\end{smallmatrix}\right)\).
The four coefficients in \(b=T_{00}+T_{10}y^{-i}+T_{01}y^{-j}
+T_{11}y^{-i-j}\) are
\[
\begin{array}{ll}
 g^2 T_{00}=-y(gu+w),& g^2 T_{11}=-gv-yw,\\
 g^2 T_{10}=g^2m+ygu+gv+yw,&g^2 T_{01}=dw .
\end{array}                                                        \tag{3}
\]
They follow by multiplying (1). In particular
\[
              T_{11}=0\ \Longrightarrow\
                  T_{10}T_{01}=d\,\det M/g^2 .                    \tag{4}
\]

Split \(h\) by parity and clear \(g^{2p}\) in (2). The possible
exponent slopes come from the \((p+1)\)-by-\((p+1)\) grid in
\(y^{-i},y^{-j}\) and one additional term from \(\alpha^p\).
Run the [affine lattice algorithm](jones-twist-loci.md#solving-the-equation).
Each branch equates the leading degrees of a pair of terms and
lowers the dimension. There are at most three steps and eight
joint parities, giving the bound above. To classify all infinite outputs
it suffices to classify lines, since every positive-dimensional
integral affine lattice contains a line in each of its directions.

## How the traces can vary

Translate any solution on a line to the origin by using its
\((\alpha,N)\) in place of \((a,M)\). Formula (1) is compatible
with this translation. Write the step as \((I,J,H)\), doubling
it if necessary to make all three entries even. Replace \(y\) raised to the
line parameter by an independent variable \(X\). Then
\[
 \begin{split}
  B&=T_{00}+T_{10}X^{-I}+T_{01}X^{-J}+T_{11}X^{k},\\
  k&=-I-J,\qquad l=p(k-3H),\qquad C=\det M,\qquad A=S a^p,\\
  P_p(B,CX^k)&=1-A X^l .                                         \tag{5}
 \end{split}
\]
This is an identity over \(\mathbb Q(y)\), because it holds at
infinitely many distinct powers of \(y\). Both \(A,C\) are
nonzero. The valuation of \(-A\) at \(y^2+1\) is 1 modulo \(p\),
so it cannot be a \(p\)-th power.

If \(l=0\), the right side is a nonzero constant in \(X\).
At three, \(B\) must be a Laurent unit by factorization, so
comparing the two terms gives \(k=0\) and constant \(B\).
At two, \(B^2=1-A+2C X^k\) is impossible for \(k\ne0\) by
the simple roots of a binomial. Again \(B\) is constant.

Now reverse direction if needed to have \(l>0\). If \(k\le0\),
the positive degree on the right forces positive degree of \(B\)
and a \(p\)-th power leading coefficient, impossible. Thus \(k>0\).
At \(X=0\) there is no pole in \(B\) by (5), and \(B(0)^p=1\).
If \(B\) is constant it is 1 since at \(X=1,y=1\) its value is
1. Equation (5) now says \(k=l,\ C=A/p\).

Suppose instead \(B\) has degree \(e>0\). If \(k<2e\) the
leading coefficient obstruction applies again. If \(k>2e\)
then \(l=k+(p-2)e\ge k\), so \(B^p\equiv1\bmod X^k\), impossible
at the first positive exponent of \(B\). For \(k=2e\) we have
\(B^p\equiv1-A X^l\bmod X^{2e}\). Modulo \(X^{2e}\) the
series is therefore \(B(0)(1-A X^l)^{1/p}\), whose coefficients
at every multiple of \(l\) are nonzero. We must have \(l=e\):
the degree \(e\) must be such a multiple, and if \(l<e\) then
\(e+l<2e\) is another one. Hence \(B=B(0)(1-A X^e/p)\).

At three the coefficients at \(2e,3e\) now require both
\(C=A^2/9\) and \(3C=A^2/9\). At two they require \(C=A^2/8\).
In this latter case \(-I=-J=e\) to supply the middle exponent,
and \(T_{11}=0,\ (T_{10}+T_{01})^2=A^2/4\). But by (4)
\[
 \left(\frac{T_{10}-T_{01}}{T_{10}+T_{01}}\right)^2
            =1-\frac{2d}{g^2}=-\frac{y^2+1}{g^2},
\]
again impossible by a simple factor. This finishes the scalar
classification. In particular the only possible directions left
are \(k=l=0\), or \(k=l\ne0\) with constant trace 1.

## Fixed exponents and the tangle exterior

In the first case \(H=0,\ I=-J\ne0\). Thus \(T_{10}=T_{01}=0\).
By (3) this means \(w=0,\ gm+yu+v=0\), precisely \(M R=L M\).
This intertwining holds before translation as well by (1).

Suppose now the tangle is rational. The two boundary full twists
on the output pair 12 and input pair 23, taken in opposite senses,
act together by \(L^2 M R^{-2}\) and preserve \(a\), up to a common
phase. Consequently the bracket is projectively unchanged.
We claim that the **tangle changes**. This implies failure of
projective bracket detection for rational three-string tangles,
so the [six-end theorem](jones-zero-through.md) gives nontrivial
Jones-one knots. In particular this implication uses no assumption
of faithfulness of a braid representation.

Suppose to the contrary that the simultaneous twists preserved
the tangle. They would extend to a homeomorphism of the exterior.
On the boundary of the exterior there are the two twist curves
around the cap pairs and possibly extra twists on the three
annuli coming from the strings. Indeed the pair homeomorphism
can be taken to agree with the specified twists on the punctured
sphere. The remaining boundary maps fix the ends of the annuli,
so are twists about their cores up to isotopy.

The two pair curves on this genus-three boundary are separating,
each cutting off a once-punctured torus. They are nonparallel,
with the third handle between them. The three meridian curves
are nonseparating and give independent classes in the first
homology of the exterior, since the strings form a rational
system. Apply [McCullough's Theorem 1](https://msp.org/agt/2006/6-3/agt-v6-n3-p11-p.pdf#page=1)
to these disjoint nontrivial twists. A pair curve cannot cobound
an annulus with a meridian by homology. If a pair curve bounds
a disk in the exterior then the through coefficient is zero,
contrary to hypothesis. Thus the two pair curves cobound a
proper annulus disjoint from the strings.

Cap this annulus by the two marked boundary disks. The sphere
cuts off a ball containing just the two cap strings, since
the other side meets the remainder of the original ball boundary
with the two through endpoints. Equivalently push the sphere
slightly inward and retain collars at the two disks. Regard the
ball as a tube \(D^2\times[0,1]\) with an arbitrary two-string
tangle inside. The tube itself can be knotted. Write \(f\) for
the coefficient of the two straight strands inside the tube.
Expanding there in the two matching diagrams shows
\[
                        a=f b_3,\qquad a_{\rm del}=f b_2
\]
up to unit phases. Here \(a_{\rm del}\) is the two-through
coefficient in the **original ball** after deleting the third
string, and \(b_j\) is the corresponding coefficient with the
tube contents replaced by two straight strands. The other
matching inside gives a cap at the boundary, so has zero
through coefficient in either calculation.

Both \(b_j\) are nonzero at \(t=-1\). Their strands all join
opposite faces, so their through coefficients are units at
\(A=1\) by crossing changes to a braid. After removal of a
common phase the coefficients are Laurent in \(t\), hence their
values at \(t=-1\) are odd. For the two-strand version the
[matching degree rule](jones-rational-fillings.md#normalizing-the-filling-line)
suffices. Consequently \(a(1)=0\) in the variable \(y\) forces
\(a_{\rm del}\) to vanish at the determinant evaluation. But
deleting one string from a rational three-string system leaves
a rational two-string system. Its two-through coefficient
vanishing at that evaluation forces the cap matching up to
framing by [rational tangle classification](https://arxiv.org/pdf/2005.08162).
Thus \(a_{\rm del}\) is zero identically, giving \(f=0\) and
then \(a=0\), a contradiction. This proves the claim without
assuming any straightening of the tube.

## Varying exponents and the mirror pairing

In the other case \(k=l\ne0,\ B=1,\ C=S a^p/p\) in the translated
coordinates. There cannot be two different nonzero exponents
\(-I,-J\) distinct from \(k\), for then \(T_{10}=T_{01}=T_{11}=0\)
in contradiction to (4). Thus \(I=J\) or one of them is zero.
In particular the possible directions are a finite list, ruling
out any affine plane of solutions even without the pairing
hypothesis.

From here assume the mirror pairing is \(S+2\), as for every
rational tangle. Thus with star inverting \(y\) and transposing
matrices, and with \(K=\left(\begin{smallmatrix}g&1\\-y&g\end{smallmatrix}\right)\),
\[
                S a a^*+\operatorname{tr}(K^{-1}M^*K M)=S+2 .    \tag{6}
\]
See the [gluing calculation](jones-singular-powers.md#no-unbounded-case-for-rational-tangles).
The translations preserve the pairing.

If \(I=J\) then \(T_{00}=1,\ T_{10}+T_{01}=T_{11}=0\). By (3)
\[
 M=\begin{pmatrix}1&-g/y\\0&0\end{pmatrix}
                    +\frac{w}{g}\begin{pmatrix}-g&-1\\-y&g\end{pmatrix}.
\]
In the trace pairing in (6) the two matrices are orthogonal
with norms \(S+2,2(S+1)\), by multiplication. Thus
\(Saa^*+2(S+1)(w/g)(w/g)^*=0\), impossible on the unit circle
arc with \(S>0\).

If just one crossing power varies, use an eigenbasis of that
crossing. It is orthogonal for \(K\) since the two eigenvalues
are \(y,1\), and can be taken over \(\mathbb Q(y)\). The trace
condition in (5) now says the two diagonal entries of \(M\)
are 1 and 0, respectively. Let \(u',v'\) denote the off-diagonal
entries and \(s_1,s_2\) the diagonal entries of the form. Their
ratio is fixed by star since \(K^*=-K/y\). Set
\[
       U=(s_1/s_2)u'(u')^*,\qquad V=(s_2/s_1)v'(v')^*,\qquad
       F=aa^* .
\]
These belong to the fixed field \(\mathbb Q(S)\) of the quadratic
extension \(\mathbb Q(y)\). By (6) and the determinant,
\[
                 U+V=S+1-SF,\qquad UV=S^2 F^p/p^2 .               \tag{7}
\]
At two, dividing \((U-V)^2\) by \((S+1)^2\) gives the square
test in the theorem. Also \(k=l=2(k-3H)\) gives the directions
stated there. At three, the functions
\[
                   -U/(SF),\quad -V/(SF),\quad (S+1)/(SF)
\]
sum to 1 and have product \(r=(S+1)/(9S)\). But
\(\mathbb Q(S)=\mathbb Q(r)\), so the following lemma rules
this out. This proves the theorem.

## A cubic with no rational section

**Lemma.** In \(\mathbb C(r)\) there are no three rational
functions with sum 1 and product the indeterminate \(r\).

Here is an elementary proof. Put \(k=\mathbb C(r)\) and
\[
               D=k[x,y]/\big(xy(1-x-y)-r\big),\qquad z=1-x-y .
\]
This ring is a unique factorization domain. Before adjoining
fractions in \(r\) one eliminates \(r\) and gets the polynomial
ring \(\mathbb C[x,y]\). Adjoining them localizes that ring
at the nonzero polynomials in \(xy(1-x-y)\).

Use \(s=x+2y\), so \(D\) is free of rank three over \(k[s]\)
by the monic equation
\[
                     x(s-x)(2-s-x)=4r .
\]
If a solution existed, substitution would give a homomorphism
\(D\to k\) onto \(k\). Its kernel is principal. Indeed factor
\(s-s_0\) with \(s_0\) the value of \(s\) at the point, and take
an irreducible factor \(f\) in the kernel. Then \(D/(f)\) is a
finite-dimensional domain over \(k\), so is a field and equals
the quotient \(k\). The determinant of multiplication by \(f\)
over \(k[s]\) has degree one in \(s\), by Smith normal form
since the cokernel has dimension one over \(k\).

Compute the same determinant at infinity. For \(h=1/s\),
\(v=x/s\) satisfies \(v(1-v)(2h-1-v)=4rh^3\). At \(h=0\) there
are three distinct roots \(0,1,-1\), each lifting uniquely to
a formal series by solving one coefficient at a time using
the nonzero derivative. Thus the determinant is the product
of the three evaluations of \(f\). The three pole orders of
\(f\), allowing negative orders, sum to one. In these branches
the pole vectors of the units \(x,y,z\) are the permutations of
\((-2,1,1)\), since exactly two coordinates have simple poles
and \(xyz=r\).

These vectors generate precisely the zero-sum triples with all
three entries congruent modulo three. Indeed for such a triple
\(a_i\), choose a common residue representative \(m\) and use
coefficients \((m-a_i)/3\) on the vectors with \(-2\) at \(i\).
A triple summing to one has two equal residues and the third
one greater by one modulo three. So by multiplying \(f\) by
units we may make its pole orders \(1,0,0\) in some order.

Represent this new element by a polynomial in \(x,y\) of
least total degree \(d\). Its leading homogeneous part cannot
vanish in all three directions \(x=0,\ y=0,\ x+y=0\).
Otherwise it is divisible by \(xy(x+y)\), and \(xy(x+y)=xy-r\)
lowers the degree. Thus at some branch the pole order is
exactly \(d\), forcing \(d=1\). But a nonzero homogeneous
linear part cannot vanish in the other two directions. This
contradiction proves the lemma.

## A second proof and its Lean boundary

The [Lean module](../Proofs/JonesCubicPoles.lean) checks a second
argument using the same three branches. It avoids the determinant
of multiplication and its degree. Instead it proves that **every
common divisor of \(x-a\) and \(y-b\) is a unit**, for nonzero
scalars \(a,b\). A point with coordinates \(a,b\) would yield a
common nonunit by factoring \(x-a\) in the kernel of evaluation.
As above, the quotient by any such irreducible factor is a field,
now because \(x=a\ne0\) leaves a quadratic equation for \(y\).

Here are the model inputs to the module.

* Use \(R=D\) and take the scalar predicate to mean membership
  in \(k\). The three places use the pole orders from the formal
  substitutions above, taking zero to have order at most every
  integer. They are defined on every element, since the maps to
  the formal Laurent field are injective. For example any kernel
  would meet \(k[s]\) nontrivially by the monic cubic and the
  domain property, whereas \(1/h\) is transcendental over \(k\).
  The coordinate having order \(-2\) is called \(x,y,z\)
  respectively at the three places.
* The normal forms start with \(ax+by+cz\), including constants.
  At each total degree \(m\ge2\) allow the three monomials
  \(y^{m-1}z,\ z^{m-1}x,\ x^{m-1}y\) with scalar coefficients.
  These span by degree reduction. In the top homogeneous part
  set \(z=-x-y\). The three displayed monomials are each
  nonzero on just one of the three directions at infinity,
  different for each. Subtract multiples matching the three
  directional values, then lower the degree using \(xyz=r\).
  This supplies the hypothesis called **span**.

From these inputs Lean proves the following steps.

1. An element having all pole orders at most one is affine
   linear. In each higher layer the coefficient of maximal
   pole order in each direction must vanish. If at least two
   pole orders are at most zero, the element is scalar.
2. If the pole orders \(a,b,c\) of a nonzero element have
   sum at most one, multiplication by positive powers of
   \(x,y,z\) achieves the bounds in step 1. The proof of
   **balance** chooses the powers by division by three with
   a correction in the three permutations of residue pattern
   \((2,2,0)\). Hence the original element is a unit and
   \(a-b\equiv0\bmod3\).
3. Suppose \(x-a=fg,\ y-b=fh\) and \(f\) is a nonunit.
   The two products have pole triples \((0,1,1),(1,0,1)\).
   Since the pole sum of \(f\) is at least two, both \(g,h\)
   have pole sum at most zero. Step 2 forces their first two
   pole orders to agree modulo three. Subtracting the product
   triples contradicts this.

The checked theorem is **Triangle.no_common_nonunit**. The model
inputs, the passage from a rational section to a common factor
and the application to tangles remain paper arguments.

## Exact checks

The [implementation](../scripts/jones-periodic-gap.py) compares
the normalized completed matrices with a direct calculation on
six boundary points, including opposite choices of the two cap
orientations. It verifies the cleared equations against matrix
powers and the line calculation on formal matrices at both
periods. The latter are algebraic fixtures only.

~~~sh
python3 -S scripts/jones-periodic-gap.py --self-test
python3 -S scripts/jones-periodic-gap.py 2 3 1 2 1 2 1 2 1 2 1 2 1 2 -3 -2
~~~

The second input fails the prime conditions at both periods,
even with a free repeated gap. It illustrates the need to keep
the four offsets. In order \(00,10,01,11\) they are
\(0,-12,0,0\).
