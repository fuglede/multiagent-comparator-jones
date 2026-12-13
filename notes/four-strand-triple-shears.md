# All Jones-one insertions on the two triples of a four-braid

Let \(a,b,c\) be the successive generators and
\(A=(ab)^3,\ B=(bc)^3\). Fix **any** four-braid \(X\) whose
closure is a knot, and \(p\ge2\). Before \(X\), insert a word
in \(A^p,B^p\) and their inverses. Use execution order for braid
lists and column action for matrices. Each nonzero power of
one letter in a freely reduced word counts as one syllable.

**Theorem (paper proof).** The syllable length of every Jones-one
insertion is bounded effectively from \(X,p\). Thus all the words
are given by two finite alternating templates, with the exponent
vectors in a finite union of integral affine lattices. More
precisely, after fixed input and output changes there are only
finitely many middle words, and at most one unrestricted power
at each end. The sum of the two end exponents is fixed for
each middle word.

If the permutation of \(X\) takes the two middle strands to the
outer strands there are only **finitely many reduced words**.
A stronger test for finiteness is given below. In the possible
infinite case a whole line of solutions requires a specific
transport of generic Burau eigenlines.

No faithfulness is assumed. The proof uses a single specialization
of the three-dimensional Burau block. A second matrix coefficient,
obtained from the trace by Cayley–Hamilton, permits simultaneous
control of both ends even for an arbitrary fixed braid.

## The two shears

Put \(q=A_{\rm bracket}^{-2},\, t=q^2,\ \delta=-q-q^{-1},\
D=1+t+t^{-1}\). In the three-dimensional one-pair block on
four strands the column basis \(e_1,e_2,e_3\) specifies the
position of the pair. A positive crossing \(i\) acts by
\(I+q e_i e_i^t G\), with \(G\) tridiagonal of diagonal
\(\delta\) and adjacent entries one. This is unitary for \(G\)
on the unit circle, by direct multiplication. Write \(f=e_2\).
A full twist \(A\) acts by one on the line
\(\xi_A=(1,-\delta,D)^t\) and by \(t^3\) on the first two
coordinate vectors. Indeed the first line is fixed by both
generators and the latter subspace carries the three-strand
one-pair block. Equivalently
\[
           A=t^3 I+(1-t^3)\xi_A e_3^t/D .
\]
Reverse coordinates for \(B\). Both twists scale \(f\) by
\(t^3\) and preserve \(E=f^\perp\).

Let \(s\) be the total signed exponent in the powered letters.
The [writhe theorem](four-strand-fifth-axis.md) requires
\(w=w(X)+6ps\in\{-3,-1,1,3\}\), determining at most one \(s\).
The folded trace becomes \(t^{3ps}U_X\) since both triples
fold to the three-braid full twist. Hence the
[trace equation](four-strand-unitary-obstruction.md#the-two-blocks)
prescribes the exact three-dimensional trace
\[
 T(t)=\frac{(1+t)t^{-(w+1)/2}-(h^2+h-1)-t^{3ps}U_X(t)}{D},
                         \qquad h=t+t^{-1}.                       \tag{1}
\]
If this division is not Laurent there are no solutions.

Specialize \(q=\zeta=e^{2\pi i/3}\), put
\(\epsilon=\zeta^2-\zeta=-i\sqrt3,\ \lambda=p\sqrt3\).
Now \(\delta=1\), \(G\) is nondegenerate, and the two powers
fix \(f\). The apparent poles cancel since
\((1-t^3)/D=t(1-t)\) takes value \(\epsilon\).
Use coordinates \((x_3,-i x_1)\) on \(E\). In those coordinates
\(A^{pk},B^{pk}\) act respectively by
\[
       T_A(k)=\begin{pmatrix}1&0\\-\lambda k&1\end{pmatrix},
       \qquad
       T_B(k)=\begin{pmatrix}1&\lambda k\\0&1\end{pmatrix}.
\]
In fact the first twist adds \(\epsilon\) times coordinate
three to coordinate one, and the second reverses their roles.
Write \(T_W\) for the shear product of the inserted word.

## A second coefficient from the trace

Write \(X\) also for the specialized block, and let
\(z=\langle f,Xf\rangle\), \(U,V\) the scaled two-coordinates
of \(Xf,X^{-1}f\) respectively, ignoring their \(f\)-components.
Neither is zero. At \(q=1\) the matrices permute four letters
on the differences of successive standard vectors. The image
of the middle difference has coefficients a signed interval
of ones. A four-cycle cannot preserve the middle pair, so at
least one outside coefficient is a sign, hence is nonzero
modulo \(1-\zeta\). The same holds for the inverse.

Let \(Y\) denote the matrix for the entire word and
\(d=(-t)^w\) its determinant. With \(T=T(\zeta^2)\),
Cayley–Hamilton and unitarity give
\[
       Y^2=T Y-d\bar T I+dY^{-1}.
\]
The two diagonal coefficients against \(f\) for \(Y,Y^{-1}\)
are \(z,\bar z\). Pairing the equation with \(f\) on both sides
and subtracting the intermediate \(f\)-component gives
\[
          -i\,\bar V\wedge T_W U
                 =Tz-d\bar T+d\bar z-z^2=:J.                     \tag{2}
\]
Here the wedge is a two by two determinant. Indeed the form on
\(E\) in the unscaled coordinates \((x_3,x_1)\) has zero
diagonal and both off-diagonals equal to minus one. This yields
the factor \(-i\) in (2). In particular (2) fixes a single
complex scalar even when the braid \(X\) mixes both subspaces.

## From (2) to all the words

Reduce the two endpoints by the
[integer shear reduction](jones-two-triple-length.md#reducing-the-endpoints).
Write \(U'=T_R U,\ V'=T_L V\). These steps preserve the
Eisenstein coordinates before the phase change, so the reductions
terminate. In operator order replace \(W\) by \(LWR^{-1}\).
Trim an initial power reading a zero coordinate on \(U'\) or a
final one reading a zero coordinate on \(V'\), if present.
There is at most one at each end. Equation (2) is unchanged
with the new endpoints and middle word.

For \(n\ge2\) syllables of the middle word, with exponents
\(k_j\), [the same determinant estimate](jones-two-triple-length.md#the-bound)
gives the stronger product bound
\[
   \frac{\lambda^2-4}4 f(U')f(V')(\lambda-2/\lambda)^{n-2}
                                \prod_j |k_j|\le |J|,             \tag{3}
\]
where \(f\) of a vector denotes the smallest magnitude of its
nonzero coordinates. Indeed the proof of (4) there only uses
the real shear matrices and the two endpoint inequalities.
Thus length and every exponent in this part are bounded. For
one middle syllable (2) is linear in its exponent with nonzero
coefficient, since neither read coordinate is zero. This also
leaves finitely many choices.

For each resulting middle word, undo the fixed changes and use
the total \(s\) to constrain the trimmed powers. If at most one
end permits a trimmed power then at most one exponent choice
remains. In particular this holds if \(|z|\ne1\), since both
plane components have norm squared \(1-|z|^2\) in the indefinite
form and a vector with a zero coordinate is null. When \(X\)
takes the middle pair to the outer pair, \(z\) reduces to zero
modulo \(1-\zeta\) by the difference calculation at one.
Its squared magnitude is a multiple of three, so cannot be one.

Equivalently take a bound for the original length by adding
the lengths of \(L,R\) and the number of possible trims to
the middle bound. Use the two possible alternating templates
at that length, allowing zero exponents. Each letter contributes
only two through channels to the trace. After extracting the
known \(t^{3ps}\), expand in \(t^{-3p k_j}\) and eliminate
the last exponent by the sum. The [Laurent equation solver](jones-twist-loci.md#solving-the-equation)
now gives all integral affine lattices with trace (1), hence
with Jones one.

## When can infinitely many reduced words occur?

For a fixed reduced middle word \(C\), suppose both trimmed
powers occur. Work now in the **generic** three-dimensional
block. In composition order the braid matrices, after cycling
the fixed pieces, have the form
\[
           X' j^{p n} C i^{p(s'-n)},\qquad X'=R X L^{-1},
\]
where \(i,j\) are the respective input and output triples,
and \(s'\) is fixed. Here \(R,L,C\) denote actual products of
powered letters. We only need the case where the two varying
syllables survive free reduction against \(C\), and where
\(i\ne j\) if \(C\) is empty. Otherwise the two trims were
already combined.

**Criterion.** Three distinct successes on this line imply
the generic matrix \(X'\) carries \(\xi_j\) to the line of
\(\xi_i\). Conversely that transport and one success suffice
for every integer \(n\).

Indeed both triple matrices preserve \(E=f^\perp\). There use
the orthogonal \(P_i,Q_i\) eigenlines, with \(P_i\) the line of
\(\xi_i\), and likewise for \(j\). Work on a small unit-circle
arc about one where the form is definite up to sign. Each
off-diagonal entry of the map \(C:E_i\to E_j\) in these bases
is nonzero as a function. For empty \(C\) the squared overlap
is \(1/D^2\), different from zero and one. For nonempty \(C\)
this follows by the [unique extreme path](jones-two-triple-twists.md#unique-extreme-paths)
with these same weights, since the end bases alternate with
the neighboring syllables. In this argument only the two by
two matrices matter.

In the full trace the varying powers therefore yield a constant
plus two terms in \(t^{3pn},t^{-3pn}\). After moving the always
fixed \(f\)-contribution aside, the coefficients of these two
terms are the respective off-diagonal entries of \(C\) times
those of the compression of \(X'\) in the reverse direction,
up to nonzero scalars. Three equal values force both products
to vanish, by the quadratic equation in \(t^{3pn}\).
Consequently this compression is diagonal. By orthogonality the
two columns of \(X'\) on \(E_j\) cannot both have a nonzero
\(f\)-component, since they share no other row. Thus either
\(P_j\) is carried to \(P_i\), or \(Q_j\) to \(Q_i\), identically
by rationality.

At \(q=1\), in the sum-zero space on four positions, \(Q_A\)
is the line of \((2,-1,-1,0)\), and \(Q_B\) its reversal.
Transporting one to the other or itself preserves the middle
pair. This contradicts the four-cycle permutation of \(X'\),
unchanged from \(X\) since all letters are pure. Thus only
the \(P\)-line transport is possible. It intertwines the two
triple actions by unitarity, so the variable powers combine
inside the trace and the criterion follows. This conclusion
is about matrices. It makes no general assertion that the
intertwining also holds in the braid group.

## Examples and checks

The [checker](../scripts/four-strand-triple-shears.py) uses
execution order throughout, so AB denotes powers of the first
triple then the second. Its optional exact lattice step is
exponential in the bound and is intended for small bounds.

~~~sh
python3 -S scripts/four-strand-triple-shears.py --solve '[1,-2,3]'
python3 -S scripts/four-strand-triple-shears.py --solve '[1,2,3]'
python3 -S scripts/four-strand-triple-shears.py --self-test
~~~

For the default step two and \(X=ab^{-1}c\) the only solution
is the freely trivial insertion. For \(X=abc\) one gets exactly
\(A^{2n},B^{-2n}\) in execution order. These give unknots by
the actual braid identity \(X A=B X\) and cyclic conjugation.
The self-test also cancels known insertions against longer
fixed braids to verify the sign in (2), endpoint reductions
and the polynomial equations on nontrivial examples.
