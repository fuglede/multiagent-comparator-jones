# Three-string powers singular at the determinant evaluation

Let \(T\) be a three-string tangle without closed components. Stack
\(n\) copies, insert **any three-braid** and close. Here we allow the
three-through coefficient \(a\) to be generically **nonzero** and
require only
\[
                        a(1)=0,\qquad y=-t .
\]
Thus the condition is at Jones variable \(t=-1\). Together with
[the case of identically zero coefficient](jones-zero-through-powers.md)
this handles all tangles singular at this one evaluation. Throughout
this note assume \(a\ne0\) in the Laurent ring.

**Theorem (paper proof).** There is an effective dichotomy.

* In the bounded case all knot closures with Jones polynomial one
  have \(n\le N\) as in (3) below, with the braid allowed to depend
  on \(n\). For each \(n\) a five-term equation yields all the braids.
* Otherwise a test on **one copy** succeeds for at least one of six
  braids. Every positive multiple of six then gives a knot with
  Jones polynomial one. For each such \(n\ge12\) the resulting knot
  is **nontrivial**.

The second case would disprove unknot detection. The proof gives a
criterion for it, with no assertion that a tangle realizing it exists.
The [double obstruction](#no-unbounded-case-for-rational-tangles) excludes
the second case for **all rational tangles**.

For the topological assertion, the permutation matching of \(T\)
has one through string, as shown below. Both faces are incompressible
by \(a\ne0\), so use the [stack theorem](jones-one-through-stacks.md)
as soon as \(n\ge8\).

## Coordinates and the five terms

As in the [completion algorithm](jones-zero-through-closures.md),
remove the common parity \(q^r\) from both blocks, for \(q=A^{-2}\),
and conjugate the two-dimensional block by
\(\operatorname{diag}(1,q^{-1})\) to get \(M\). Use
\[
 L=\begin{pmatrix}y&1\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&0\\-y&y\end{pmatrix},\qquad
 Z=(LR)^3=-y^3 I,\quad z=-y^3,\quad S=-y-y^{-1}.
\]
The three-through coefficient of an unphased braid is one.
At \(y=-1\) the three-through coefficient of the tangle is zero
or a sign according as its matching has one or three through strings.
The latter is impossible by reduction modulo two from \(a(1)=0\).
The [doubled-tangle identity](jones-periodic-three-determinant.md)
gives \(\det M(1)=0\).

For \(n\ge2\) it is necessary that
\(\lvert\operatorname{tr}M(1)\rvert=1\), by the rank-one power
identity at 1 and the unit value required there. Otherwise take
\(N=1\). If it holds, change the common sign and conjugate by a
braid \(U\) to get \(M(1)=E_{11}\), as in the
[power calculation](jones-zero-through-powers.md#put-every-power-in-the-same-coordinates).
Put \(F=\operatorname{tr}M+Sa\). Multiply **both** blocks by
\(y^{-e}\) for \(e=-F'(-1)/F(-1)\), and reuse \(M,a\) for the result.
These phases normalize the exponent of the closure. Indeed after
conjugation the permutation matching has output cap 12 and input cap
23 by reduction modulo two. Hence \(F(-1)=\pm1\), and the exponent
follows by the zero derivative of a knot polynomial at \(t=1\).
The cyclic orientations of the single copy are compatible under
repetition, so the omitted writhe and crossing phases simply repeat.
In particular \(\operatorname{tr}(M^n)+S a^n\) now has derivative
zero at \(y=-1\) for every \(n\).

By the upper left entry test at 1 all remaining braids in these
coordinates have form \(G Z^h\), with \(G=R^iL^j\), or
\(U^{-1}G Z^h U\) in the original coordinates. All give knots.
The \(i+j\) signed crossings on opposite ends contribute correction
\(y^{-i-j}\). The mixed full twist correction is \(z^{-h}\), by the
[triple twist calculation](jones-triple-twist.md), cancelling the
central action in the matrix block. Evaluating at \(y=1\) fixes
the sign of the desired monomial. There is also a writhe
correction **inside** the tangle, since the orientations of
the two outer cap strings can change. Let \(u=i\bmod 2\),
\(v=j\bmod 2\), \(m=\min(n,2)\). Put
\[
       Q=\operatorname{tr}(M^m R^u L^v)+S a^m,\qquad
       d=-Q'(-1)/Q(-1)-u-v .
\]
Then \(3\mid d\) and this correction is constant within each
parity for all \(n\ge2\) by the
[outer cap argument](jones-zero-through-powers.md#put-every-power-in-the-same-coordinates).
For \(m=2\) the term \(S a^m\) makes no contribution to the
value or derivative since \(a(-1)=0\). The exact test is
\[
             \operatorname{tr}(M^n G)+S a^n z^{-h}=y^{i+j+d}.     \tag{1}
\]
To solve it at fixed \(n\), fix the two parities, multiply by
\((y-1)^2\) and substitute \(h=2k+w\), \(w=0,1\).
To the four terms with slopes \(1,y^i,y^j,y^{i+j}\) add the fifth
\[
                      (y-1)^2 S a^n z^{-w} y^{-6k}.
\]
Apply [the lattice algorithm](jones-twist-loci.md#solving-the-equation)
in \(i,j,k\) and restrict the outputs to the chosen parities.
For \(n=1\) one may instead need distinct left and right
operations \(U,V\) taking \(M(1)\) to \(E_{11}\). If its entries
are not primitive there is no solution. Otherwise normalize \(UMV,a\)
by the same derivative formula, and use \(V G Z^h U\) for the
original braid. This covers the trace obstruction case as well.

## The six tests

Set \(c=\det M\). In the normalized power coordinates require
\[
    \operatorname{tr}M=1+c,\qquad c=\epsilon y^\ell a,\qquad
    \operatorname{tr}(M G)=y^{i+j}+c(\operatorname{tr}G-y^{i+j}),    \tag{2}
\]
with \(\epsilon=\pm1\), \(\ell\in\mathbb Z\), and one of the pairs below.

| \((i,j)\) | \(b\) |
|---|---:|
| \((1,-1),(-1,1)\) | 0 |
| \((1,3),(3,1)\) | 1 |
| \((-1,-3),(-3,-1)\) | \(-1\) |

Let \(D\) be the largest minus smallest exponent among **all** entries
of \(M\) together and put \(r=\min(\operatorname{ord}_1 a,\operatorname{ord}_1 c)\)
with order \(+\infty\) for zero. Set
\[
               N=\max\{14,D,\lfloor(50D+22)/r\rfloor\}.            \tag{3}
\]
For \(n>N\) the exact list of solutions of (1) consists of the
pairs passing (2), subject to
\[
                        (\epsilon y^\ell)^n z^{h+b}=1.            \tag{4}
\]
Sufficiency holds for **all** positive \(n\). The characteristic
roots in (2) are \(1,c\), distinct at 1. Thus by the recurrence,
\(\operatorname{tr}(M^nG)=y^{i+j}+c^n(\operatorname{tr}G-y^{i+j})\).
The last parenthesis is \(-Sz^b\) in the table by multiplication.
Now (4) makes the raw expression on the left of (1) a monomial,
so the knot has Jones one by value and derivative at \(t=1\).
This also forces \(d=0\) for the corresponding completion.
In particular \(6\mid n\) allows \(h=-b-n\ell/3\).

## Necessity above the bound

Write \(\lambda,\mu\) for the eigenvalues with values 1 and 0
at one, and \(P=(M-\mu I)/(\lambda-\mu)\). If (1) holds,
\[
       f=\lambda^n\operatorname{tr}(PG)-y^{i+j+d}
          =-\mu^n\operatorname{tr}((I-P)G)-S a^n z^{-h}
\]
vanishes to order at least \(nr\) at one. This includes \(c=0\),
with \(\mu=0\). The [five-column Wronskian bound](jones-zero-through-powers.md#a-wronskian-at-one-point)
applied to the **left** expression gives \(nr\le50D+22\) unless
\(f=0\) identically. Indeed shifting the common matrix by a monomial
only shifts the target power by a multiple of \(n\), and the argument
from (4) there through the norm estimate needs just the order of \(f\).
Likewise the [local lifting test](jones-zero-through-powers.md#a-short-independent-test-by-lifting-the-first-few-coefficients)
still excludes all \(nr\) above the tested jet length whenever its
residue and Jacobian conditions hold.

Take \(n>N\). We have the two identities
\[
 \lambda^n\operatorname{tr}(PG)=y^{i+j+d},\qquad
 \mu^n\operatorname{tr}((I-P)G)=-S a^n z^{-h}.                     \tag{5}
\]
In particular \(\mu\ne0\). If the roots are quadratic conjugates,
conjugating the first equation contradicts the second at \(y=1\).
Hence both roots are rational in \(y\) and Laurent by integrality.
After the shift putting the entries in degrees \(0,\ldots,D\),
both roots are polynomials of degree at most \(D\), by their monic
equation and growth at infinity. At any finite nonzero root of
\(\lambda\), the pole order of \(\operatorname{tr}(PG)\) is at most
\(D\) from the denominator \(\lambda-\mu\). Since \(n>D\), the
first identity excludes all such roots. Undoing the shift,
\(\lambda\) is a monomial with coefficient one.

At \(y=-1\) the matching gives \(\det M(-1)=0\), so \(\mu(-1)=0\).
The derivative of \(\lambda^2+\mu^2+S a^2\) there is zero, forcing
\(\lambda'=0\) there. Thus \(\lambda=1,\ \mu=c\) by the
two-copy closure. We still need to show that \(d=0\).

With \([j]=(y^j-1)/(y-1)\) we have
\[
  \operatorname{tr}G-y^{i+j+d}
   =1-(y^2-y+1)[i][j]+y^{i+j}(1-y^d)=-S(a/c)^n z^{-h}.            \tag{6}
\]
Since \(S\) has only simple zeros and \(n>1\), \(a/c\) is Laurent.
Multiplying (6) by \((y-1)^2\) gives a nonzero Laurent polynomial
with at most \(3+3+4+3=13\) terms on the left, using
\(\operatorname{tr}G=y^i+y^j-y[i][j]\). At a finite nonzero
point its vanishing order is at most 12 by the Vandermonde
determinant on the exponents and Euler differentiation. Thus
\(n>14\) forces \(a/c\) to be a monomial. Its rational coefficient
has integral \(n\)-th power by the coefficients in (6). At a
primitive sixth root of unity the left side has modulus at most
three and \(-S=1\). The coefficient therefore has modulus one.

Finally at one, \(1-ij=\pm2\). The six possible pairs are precisely
the table. For each, the left side of (6) equals
\(-S z^b+y^{i+j}(1-y^d)\). Thus \(S\) divides \(1-y^d\), so
\(4\mid d\). If \(d\ne0\) then \(|d|\ge12\) since \(3\mid d\).
But \((1-y^d)/S\) has \(|d|/2\) nonzero terms by geometric
division, while (6) expresses it as a difference of two monomials
up to a unit. Hence \(d=0\). Substitution into (5) gives the
remaining matrix trace identity in (2), and (6) gives (4).

## No unbounded case for rational tangles

In fact (2) is impossible for a rational three-string tangle.
Use only its first two equalities. There is a stronger test for
arbitrary tangles. Let \(W\) be the bracket pairing of \(T\) with
itself, gluing it to its mirror at corresponding ends, with one
circle worth one. If those two equalities hold then
\[
             \frac{W-1}{S+1} = a a^* + f f^*,\qquad
             f\in\mathbb Z[y^{\pm1}],\quad f^*(y)=f(y^{-1}).       \tag{7}
\]
Moreover the **constant coefficient** on the left must be at
least five. For rational tangles \(W=\delta^2=S+2\), since the
boundary homeomorphism cancels against its reflection and the
double of the original matching is the three-component unlink.
This gives constant coefficient one and proves the exclusion.

Here is the argument. On the unit circle let
\[
 H=\begin{pmatrix}\delta&q^{-1}\\q&\delta\end{pmatrix},\qquad
 K=qH=\begin{pmatrix}y-1&1\\-y&y-1\end{pmatrix},\qquad
 \det H=S+1,\qquad \delta=-q-q^{-1}.
\]
The [gluing formula](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings)
in our basis is
\[
 W=S|a|^2+\operatorname{tr}(M^\dagger M),\qquad
 M^\dagger=H^{-1}M^*H
\]
where the star on a matrix includes transpose. The phases have
modulus one, and the conjugating braids preserve the pairing.
Write \(N=M-I\). The trace condition says \(\det N=0\). Since
\(|c|=|a|\) and \(\operatorname{tr}N=c-1\), we have
\[
  W-1-(S+1)|a|^2 =
                  \operatorname{tr}(N^\dagger N)-|\operatorname{tr}N|^2.
                                                                    \tag{8}
\]
To see why the two arcs of the unit circle work together, use a
basis with form \(\operatorname{diag}(1,\sigma)\), up to a global
sign, where \(\sigma\) is the sign of \(S+1\).
If \(N=\left(\begin{smallmatrix}x&u\\v&w\end{smallmatrix}\right)\),
the right side is
\(\sigma(|u|^2+|v|^2)-2\operatorname{Re}(x\bar w)\).
Since \(xw=uv\), multiplying by \(\sigma\) makes it nonnegative.
Thus even on the indefinite arc \((W-1)/(S+1)\ge |a|^2\).
[Lean](../Proofs/JonesSingularNorm.lean) checks this pointwise
inequality in real coordinates for either sign.

For (7), in the original basis factor \(N=u v^{\mathsf T}\)
over the integral Laurent ring. Take a nonzero column, divide
out the gcd of its entries, and all other columns are integral
multiples by unique factorization. The zero matrix is immediate.
By expansion, for any Hermitian \(H\) of size two,
\[
  (u^*Hu)(v^{\mathsf T}\operatorname{adj}(H)\bar v)
       -\det H\,|v^{\mathsf T}u|^2
                         =|\det(Hu,\bar v)|^2 .
\]
This is (8) multiplied by \(S+1\). On the right we may replace
\(H\) by \(K\), so the determinant there is an integral Laurent
polynomial \(g\) in \(y\).

Since the gluing pairing is regular everywhere on the unit circle
by its diagram definition, (8) multiplied by \(S+1\) shows that
\(g\) vanishes at both roots of \(S+1\).
Divide \(g\) by \(S+1\), a unit times the monic \(y^2-y+1\),
to obtain an integral Laurent \(f\). Equation (8) gives (7).

Finally \(W(1)=0\) by the double at the determinant evaluation,
and \(W(-1)=4\) by the matching. Thus \(f(1)=\pm1\), in particular
its coefficient square sum is at least one. Also the derivative
of \(1+c+Sa\) at \(-1\) is zero, so
\((\epsilon(-1)^\ell+2)a'(-1)=0\). The nonzero \(a\) has a double
root at \(-1\). Its coefficient square sum is even by \(a(1)=0\),
and cannot be two, since a binomial has only simple nonzero
roots. This proves the claimed lower bound by taking constant
coefficients in (7).


## Two examples with all braids and powers determined

Start with the matching 12 in the
[six-end convention](../scripts/jones-periodic-three.py) and apply
in order \(g,(\sigma_1\sigma_2)^6,g^{-1}\). The entries of \(g\)
give generator indices in execution order. In both examples
\(U=V=I,\ r=1\).

Both examples have solutions **only at \(n=1\)**, and all their
Jones-one closures are unknots. Write \(s=0\) for \(g=(2,3)\)
and \(s=1\) for \(g=(2,4,3)\). In coordinates \(i-s,j,h\)
the answers are the two lines and four points
\[
   (0,j,0),\quad (i',-1,0),\quad
   (2,0,-1),\quad(1,1,-1),\quad(-1,-3,1),\quad(-2,-2,1).
\]
In fact the two lists must be translates. The extra 4 in
\(g\) commutes with 2, and initially acts on a cap. Its inverse
at the end shifts the bottom braid by \(R^{-1}\).

**Orientation check.** At \(s=1\) the offsets in order
\(00,10,01,11\) are \(0,12,12,12\) at one copy and
\(0,12,12,24\) at all higher powers. Omitting these shifts
would incorrectly discard **all** the one-copy solutions here.
The local lifting test with prime 11 and four coefficients,
including both nonzero offsets for higher powers, excludes
\(n>4\). The five-term equations settle powers 1 through 4.

For \(s=0\) the corresponding offsets are \(0,-12,0,0\)
and \(0,-12,0,-12\). The normalized \(M\) has top row \(1,B\)
and bottom row \(0,c\). Thus
\[
       f=y^j\left(1-y^{i+d}-\frac{y[i]B}{1-c}\right).
\]
At 1 its first derivative is \(-12i-d\), since \(B'(1)=11\).
For \(n\ge2\) we therefore need \(i=0\) or \(i=1\). At zero
\(f=0\) identically with remaining equation
\(c^n=-Sa^n z^{-h}\), impossible by the simple zeros of \(S\).
At one \(f\) has order two by direct expansion, so \(n\le2\).
The five-term equations exclude two and give the stated list at one.

**Triviality.** By the translation take \(s=0\). For the two
lines, transfer the gap and the preparation of the triple
twist to the complementary matching of three straight strands.
In execution order this applies
\((\sigma_2^{-i},\sigma_1^{-j},\sigma_2,\sigma_3)\) to that
matching. If \(i=0\), the last two of the three upper meridians
are inverses. If \(j=-1\), the upper triple after the last
three moves is formed from the previous ends \(2,3,4\).
Those lie in the subgroup generated by the initial second and
third meridians. In either case the
[rank test](jones-periodic-face-rank.md) gives a cap disk,
so the triple twist preserves this tangle. Removing the
twist leaves the elementary matching with powers on the caps
and hence the unknot.

For the four points, start with the three meridian generators
of matching 12 and propagate by the
[boundary action](jones-periodic-face-rank.md#computing-the-rank)
through the whole word including the gap. If the outputs are
\(x_1,\ldots,x_6\), impose \(x_i x_{7-i}=1\) for \(1\le i\le3\).
These are the relations from the complementary matching by
van Kampen. In the order of the four points the shortest
cyclically reduced relator has length \(2,2,4,6\), respectively.
Each contains the third generator exactly once. Eliminating
it leaves a relation of length two containing each remaining
generator once. Thus the group is cyclic and hence infinite
cyclic by abelianization. This [characterizes the unknot](https://stanford.edu/~sfh/knot.pdf#page=68).

The [script](../scripts/jones-singular-powers.py) checks these
lists and tests the exceptional branch on a synthetic matrix
pair, with no assertion of geometric realizability. Run

~~~sh
python3 -S scripts/jones-singular-powers.py --self-test
python3 -S scripts/jones-singular-powers.py --power 1 2 3 1 2 1 2 1 2 1 2 1 2 1 2 -3 -2
~~~

The analytic and topological arguments are paper proofs. The
calculations use exact arithmetic and the pointwise inequality
has the separate Lean check above.
