# Large twists of arbitrary width with a uniform threshold

Use \(2m\) ends on each cut, \(m\ge3\), in two rows of \(m\).
Begin with a tangle \(X\), pass through pieces \(B_i\) between
nested cut spheres, and close against \(Z\). Twist one entire
row between pieces. In execution order the diagram is
\[
           X,F^{k_0},B_1,F^{k_1},\ldots,B_n,F^{k_n},Z ,
           \quad F=(\sigma_1\cdots\sigma_{m-1})^m,\quad n\ge1 .
\]
Test knothood at zero powers since full twists preserve the
pairing. Use compatible diagrams at the cuts. The pieces can
be arbitrary tangles in the shell with \(2m\) ends on each
of its two boundary spheres.

**Theorem (paper proof).** For \(m\) an odd prime, suppose that

* every string of each of \(X,Z\) joins opposite rows, and
* every \(B_i\) connects inner to outer ends and sends the
  first row to a set meeting both rows.

For fixed endpoints and a fixed finite collection of allowed
pieces there is an effective number \(K\) such that **every
knot** of the displayed form with all \(|k_j|\ge K\) has Jones
polynomial different from one. The number of pieces and their
order are unrestricted, as are the signs and congruence classes
of the exponents. The untwisted diagram can be knotted.

There is a version for **every** \(m\ge3\) using simple
nonvanishing tests (1) below. The proof uses one derivative
at a width-dependent root of unity. For \(m=3\) the
[direct three-strand estimates](jones-shell-growth.md) give
more local constants. For \(m>3\) one has to control the lower
through-strand blocks, which can act nontrivially at the root.

## Cut coordinates and hypotheses

Let \(q=A_{\rm bracket}^{-2},\, t=q^2,\ d=-q-q^{-1}\),
\([j]=(q^j-q^{-j})/(q-q^{-1})\). Choose \(q_*\) primitive
of order \(m\) for odd \(m\), order \(2m\) for even \(m\).
Then \(t_*=q_*^2\) is primitive of order \(m\) and
\([2]_*\ne0\). Use a star on a function to mean evaluation,
and a dot for \(\partial=t\,d/dt=(q/2)d/dq\) **before**
evaluation.

Use the matching basis of the diagram algebra on \(m\)
strands. Write \(I\) for \(m\) straight strands, \(\pi\)
for that coefficient, and \(G\) for the symmetric gluing
matrix \(d^{\#\rm circles-1}\). Work bilinearly, absorbing
the reflection convention into the chosen output vector
\(Z\), so closure is \(Z^t G x\). Include all oriented
crossing phases in the piece matrices and endpoint vectors.
Only finitely many orientations need be considered for a
finite collection. For a piece there is a matrix \(B^\vee\)
satisfying \(G B=(B^\vee)^t G\), obtained by gluing the
piece on the opposite side, with the same scalar phases.
This is a diagram identity, independent of invertibility of
\(G_*\).

Let \(p\) be the generic diagram algebra idempotent on the
all-through block and zero elsewhere. It has \(\pi p=1\).
The vector \(w=((t^m-1)p)_*\) is well defined as proved below.
The general hypotheses are
\[
        \pi X_*\ne0,\qquad \pi Z_*\ne0,\qquad
                   \pi B_* w\ne0\quad\text{for every piece}.       \tag{1}
\]
They are unchanged by omitting the overall phases on the pieces.

## Only two blocks have to be combined

Use the [generic block decomposition](jones-powers-blocks.md#generic-blocks-and-full-twist),
indexing by the number of pairs \(j\) on a row. Write \(P_j\)
for the operator projecting to block \(j\), equivalently left
multiplication by its central idempotent. In particular
\(P_0=p\pi\). Reflection fixes the central idempotents, so
\(G P_j=P_j^t G\). This also follows from spectral interpolation
since the full twist without crossing phases is fixed by
horizontal reflection of the diagram algebra (reverse its word,
using the same coefficients). By the
[closure trace](jones-powers-blocks.md#the-closure-trace),
\[
                G P_0=c\,\pi^t\pi,\qquad
                c=(-1)^{m-1}[m+1]/[2].
\]
In particular \(c_*=1/[2]_*\ne0\) for the choices above.

The operators \(P_j\) with \(j\ge2\) are regular at \(q_*\).
For details, the diagram-to-block map is triangular with diagonal
maps right multiplication by the standard module Gram matrices.
For \(j\) pairs the Gram determinant is, up to sign,
\[
      \prod_{l=1}^j
          \left(\frac{[m-2j+1+l]}{[l]}\right)^{b_{m,j-l}},
          \qquad b_{m,s}=\binom ms-\binom m{s-1}.
\]
This is [Ridout–Saint-Aubin, Theorem 4.7](https://arxiv.org/pdf/1204.4505#page=20),
with parameter \(-q\) for our loop convention. All indices
are strictly between zero and \(m\) for \(j\ge2\).
Consequently solving for an idempotent in such a block uses
only regular inverses: the components with fewer pairs start
at zero. For \(j=1\) the determinant has a simple zero
since it is \(\pm[m]\), so the inverse has at most a simple
pole. This proves the claimed regularity of \((t^m-1)p\).
Also \(\pi w=0\) and \(G_* w=0\) since \(G p=c\pi^t\).
The pole is genuine: the one-pair diagram coefficients of
\(p\) must cancel the identity matrix on the one-pair block,
so they are minus the inverse one-pair Gram matrix.

Up to the oriented scalar the full twist has eigenvalues
\(t^{j(m-j+1)}\). For \(k\) full twists, factor out the
normalized block-one scalar \(t^{\lambda k}\) where
\(\lambda=(3s^2-m(m-2))/4\) and \(s\) is the orientation
sum of the selected strands, by the
[twist formula](jones-twist-loci.md#laurent-interpolation).
The remaining matrix is
\[
    L_k=I_{\rm op}+(t^{-mk}-1)P_0+
           \sum_{j\ge2}(t^{e_j k}-1)P_j,\qquad
                e_j=j(m-j+1)-m.
\]
At the root, writing \(r=k\bmod m\), this gives
\[
       (L_k)_*=R_{r,*}-k w\pi,\qquad
       R_r(q)=I_{\rm op}+\sum_{j\ge2}(t_*^{e_j r}-1)P_j(q).         \tag{2}
\]
In particular one can compute \(w=(I-F^m I)_*/m\), using
the phase-free twist action here. No idempotent calculation
is needed for testing (1).

## The first derivative of all closures at once

At any cut carry the pair \((x,y)\), where \(x\) is the
evaluated matching vector and \(y\) is the evaluated derivative
of \(G\) times the moving vector, **including** the derivative
of that vector. Use the fixed matrix \(G_*\) below.
A shell acts on this pair by
\[
  \mathcal B(x,y)=
      (B_* x,\ (B^\vee)_*^t y+(\dot B^\vee)_*^t G_*x).
\]
The closing derivative is the fixed functional
\(\mathcal E(x,y)=Z_*^t y+\dot Z_*^t G_* x\).

For a twist, suppress only the constant of modulus one
\(t_*^{\lambda k}\) **after** differentiation. Its pair action
is precisely
\[
 \begin{split}
 \mathcal L_k(x,y)&=\mathcal R_r(x,y)+k\mathcal T_r(x,y),\\
 \mathcal R_r(x,y)&=(R_{r,*}x,\ R_{r,*}^t y+\dot R_{r,*}^t G_*x),\\
 \mathcal T_r(x,y)&=(-w\,\pi x,\ -m c_*\pi^t\pi x+C_r G_*x),\\
 C_r&=\lambda R_{r,*}^t+
                  \sum_{j\ge2} e_j t_*^{e_j r} P_{j,*}^t .
 \end{split}                                                     \tag{3}
\]
To verify the second coordinate use \(G P_0=c\pi^t\pi\)
*before* differentiating. Its multiplier vanishes at the
root, contributing only \(-mk c_*\pi^t\pi x\). The derivatives
of the regular scalar multipliers and the overall orientation
phase give \(k C_r G_*x\). The remaining derivative uses
\(G R_r=R_r^t G\). In particular there is no \(k y\) term.
On \(G_*x=0\), the entire linear coefficient in \(k\) is
a single fixed vector times \(\pi x\). Its first coordinate
remains in \(\ker G_*\) even after applying any \(\mathcal B\).

## Explicit uniform estimate

Write \(z=(x,y)\), \(u=|\pi x|\), \(g=\|G_*x\|\) using
maximum norms. Let \(\mu>0\) be the minimum of one, the
magnitudes \(|\pi B_* w|\), and \(|m c_*\pi Z_*|\).
All maxima and minima may be taken over the finitely many
orientations as well. Choose \(C\ge1\) so that, for every
piece and residue,
\[
 \begin{split}
 \|\mathcal B\mathcal T_r z\| &\le C(u+g),\\
 \|\mathcal B\mathcal R_r z\|,\quad
 \|G_* (\mathcal B\mathcal R_r z)_x\|,\quad
 |\mathcal E\mathcal R_r z|&\le C\|z\|,\\
 |Z_*^t C_r G_*x|&\le Cg .
 \end{split}
\]
Here the subscript \(x\) selects the first component. Row sums
on the displayed matrices suffice, using (3) as a map from
\((\pi x,G_*x)\) for the first bound. Enlarge \(C\) so
\(\|G_*\|\le C\) and for the initial pair
\(z_0=(X_*,\partial(G X)_*)\) we have
\(\|z_0\|\le C u_0\), \(u_0=|\pi X_*|>0\).
Take
\[
          M=4C(1+C^2)/\mu,\qquad K=\lceil 4C^2 M/\mu^2\rceil .
\]
One may use a smaller positive rational lower bound for \(\mu\)
and a rational upper bound for \(C\) to avoid any rounding issue.

Divide each pair update by its signed exponent \(k\), in addition
to the unit phases already suppressed. Assume \(\|z\|\le M u\)
and \(g\le C^2 u\), true initially. The contribution from
\(\mathcal R_r/k\) in each of the second-line bounds is at most
\(\mu^2 u/(4C)\). After the twist and next shell, (3) gives
\[
 \begin{split}
 u' &\ge\mu u-\mu^2 u/(4C)\ge \mu u/2,\\
 g' &\le\mu^2 u/(4C)\le\mu u'/(2C),\\
 \|z'\|&\le C(1+C^2)u+\mu^2 u/(4C)\le M u'.
 \end{split}
\]
The bound for \(g'\) uses \(G_*B_*w=0\). After at least one
shell the stronger estimate \(g\le\mu u/(2C)\) therefore holds.
At the final twist the derivative after scaling has magnitude at
least \(\mu u-Cg-\mu^2 u/(4C)\ge\mu u/4\) by (3). Restoring
the removed factors proves
\[
       |\partial V(t_*)|\ \ge\ \frac{\mu}{4}
         \left(\frac{\mu}{2}\right)^n u_0\prod_{j=0}^n |k_j|>0 .
\]
This proves the assertion independently of how often the pieces
are used.

## Why permutations suffice at prime widths

Write \(T_i=1+q E_i\) for a positive generator and \(T_\sigma\)
for a reduced positive permutation braid. The generic projector is
\[
              p=\frac{\sum_{\sigma\in S_m} t^{-\ell(\sigma)}
                                      T_\sigma I}
                      {\sum_{\sigma\in S_m} t^{-\ell(\sigma)}} .
\]
Indeed \(T_i^2=(1-t)T_i+t\). Pairing permutations whose
lengths differ by one under an adjacent swap shows the numerator
is fixed under multiplication by every \(T_i\) on either side.
Hence its normalized value kills every \(E_i\), and its
all-through coefficient is one. The denominator, by inserting
each new symbol in all positions, is a Laurent monomial times
\(\prod_{j=1}^m[j]\).

Suppose \(m\) is an odd prime. Thus \([m]p\) can be evaluated
at \(q_*\) and reduced further modulo \(1-q_*\) to the field
with \(m\) elements, since \([j](1)=j\) for \(j<m\).
This reduction is evaluation at one modulo \(m\), using
\(\Phi_m(1)=m\). The vectors \(w\) and \(([m]p)_*\) differ by
a nonzero scalar, so for a transition we test the latter.

At one a shell whose strings all travel inner to outer can
be replaced by its permutation up to sign, and the same
holds for the endpoint tests with all strings across. See the
[crossing-change justification](jones-shell-growth.md#the-diagram-only-conditions).
The through coefficient for the endpoints is then a sign at
one. For a shell permutation \(\sigma\) with \(l\) points of
the first row staying in that row, one has
\[
         \pi(\sigma p)(1)=\frac{(-1)^{m-l}}{\binom m l}
\]
for the phase-free permutation action. To see it, permutations
within the rows fix \(p\) and the covector \(\pi\), so use the
representative swapping the two ends of \(m-l\) of the straight
pairs. In the average defining \(p(1)\), a permutation of the
top row contributes only if it preserves the subset being
swapped. Otherwise there is a cap within a row, and its straight
coefficient is zero: a row permutation can put that pair
adjacent, after which it is an actual cap up to crossing changes.
For a preserving permutation its conjugate by the swap lies
within the rows, so one gets the value for swapping the
\(m-l\) pairs on \(I\) itself. This is \((-1)^{m-l}\), since
exchanging the ends of one paired arc acts by minus one
(transport to an adjacent pair at one). There are
\(l!(m-l)!\) contributing terms as asserted.

Thus \(\pi(B[m]p)\) at one equals, up to sign,
\(m/\binom m l\), a unit modulo \(m\) for \(0<l<m\) since
the binomial has just one factor \(m\). This proves (1).

## Examples and checks

The [checker](../scripts/jones-width-shell.py) uses the action
on \(I\) from (2) to compute \(m w\) directly modulo the
cyclotomic polynomial. It tests (1) for boundary braids,
starting and closing with preparations on \(I\). It does not
test connectivity or compute the numerical threshold.

~~~sh
python3 -S scripts/jones-width-shell.py 5 '[[5],[-5,3,4]]'
python3 -S scripts/jones-width-shell.py --self-test
~~~

For these two pieces the scaled transitions are \(5-5q^2\)
and \(5q^3-5\) modulo \(\Phi_5(q)\). The self-test also checks
the paired derivative formula directly at widths three, four
and five. For \(x\) in the radical, on increasing \(k\) by
\(m\) in the phase-free twist action, the change in the paired
Euler derivative against \(I\) is \(-m^2 c_*\pi x\) by (3)
with the phase-free block-one exponent \(m\). The test takes
\(x=T_m(m w)\) and checks the Laurent derivative at \(k=-1,2\).
These are small fixed checks of the calculation. The uniform
theorem and the prime-width argument are paper proofs.
