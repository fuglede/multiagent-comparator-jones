# A writhe bound for a closed four-braid with Jones polynomial one

**Theorem (paper proof).** If a four-strand braid closes to a knot with
normalized Jones polynomial one, its writhe belongs to
\(\{-5,-3,-1,1,3,5\}\). There is no word length or normal form hypothesis.

The [folded image table](#the-other-folded-images) then gives
[exact conditions for twisted powers](#application-to-full-twists-of-proper-powers)
and [detection for periodic and reducible four-braids](#detection-for-periodic-and-reducible-four-braids).
The [folded signature and quadratic obstruction](four-strand-folded-signature.md)
further constrain the hyperbolic case and exclude the six folded traces
in the KLS eigenvalue test.
All braid-level conclusions in this note are paper proofs. The ordered
algebra is checked in Lean, and a short exact polynomial calculation in
Python supports the folded image table.

[Korzun, Lanina and Sleptsov](https://arxiv.org/abs/2402.02553)
test unitarity numerically for particular folded traces in the subsection
on eigenvalues. We use a single point depending on the writhe and exclude
the entire interval of possible folded traces simultaneously. The key is
to use the sign of a cubic discriminant as well as a bound on a trace.

## The two blocks

Write \(w\) for writhe, which is odd since the permutation is a four-cycle.
Let \(T,U\) be the traces of the standard and folded Burau matrices (sizes
three and two). With \(s=t+t^{-1}\), the
[coefficient identity](../Proofs/FourStrandUnitConstraints.lean)
`unitJones_loopWeightedTracePolynomial` gives
\[
  s^2+s-1+(s+1)T+U=(1+t)t^{-(w+1)/2}.                       \tag{1}
\]
This holds at every nonzero complex \(t\) by evaluation of the Laurent
polynomials. The folded word replaces generator 3 by generator 1.

Suppose \(|w|\ge7\). Set
\[
  \phi=2\pi/(3w),\qquad t=e^{2i\phi},\qquad r=2\cos\phi,
  \qquad j=i\sqrt3,\qquad d=(1+j)/2.
\]
Then \(s=r^2-2\), and the right side of (1) is \(r(-1-j)/2\).
Each generator has determinant \(-t\), so both word determinants equal
\((-t)^w=-e^{4\pi i/3}=d\). This choice works for either sign of \(w\).

We have \(1911/1000 < r\le 2\). Indeed, for
\(C_7(x)=x^7-7x^5+14x^3-7x\),
\[
 C_7(1911/1000)+1=-2992074460834441529/10^{21}<0.
\]
If \(1911/1000\ge 2\cos(2\pi/21)\), it would equal \(2\cos u\) for
some \(0\le u\le 2\pi/21\), giving \(C_7(2\cos u)=2\cos(7u)\ge-1\).

Both matrices are unitary in positive Hermitian forms. In either dimension
use the tridiagonal matrix \(H\) with diagonal \(r\), upper diagonal
\(-e^{-i\phi}\) and lower diagonal \(-e^{i\phi}\). Its successive leading
minors are \(r,r^2-1,r(r^2-2)\), stopping at the dimension in use.
All are positive. In the [column convention](../Proofs/FourStrandTrace.lean)
the positive generator is
\(I-e^{i\phi}e_k e_k^* H\), as one sees from its changed row.
It acts by \(-t\) on \(e_k\) and fixes the orthogonal complement.
The negative generator is its inverse. In particular every eigenvalue
has modulus one.

## The discriminant

Write \(T=-a-jb\) for real \(a,b\). The two folded eigenvalues have
product \(d\), hence are \(e^{i\pi/6}e^{\pm i\alpha}\) for some real
\(\alpha\). Thus \(U=-(3+j)y\) with \(3y^2\le1\). Their difference is
\(j(3+j)m\) for real \(m\).

For standard eigenvalues \(p,q,h\), their second elementary symmetric
function is \(d\overline T\). The cubic discriminant divided by \(d^2\)
is nonpositive, since
\[
 F=\left(\frac{(p-q)(q-h)(h-p)}{pqh}\right)^2\le0.
\]
Conjugating the quotient replaces each root by its inverse, negating
the quotient. This also covers coinciding roots. Expanding the discriminant
of \(X^3-TX^2+d\overline T X-d\) gives
\[
 F=|T|^4-8\operatorname{Re}(T^3/d)+18|T|^2-27.
\]
The substitution \(c=a-3b\) makes the useful coefficients positive.
In fact, for \(N=c^2+6cb+12b^2\),
\[
 F=N^2+4(c^3+18c^2 b+72cb^2+72b^3)+18N-27.               \tag{2}
\]

## Lower bounds independent of the word

Separating (1) into real and imaginary parts gives
\[
  2(s^2+s-1)-2(s+1)a-6y=-r,\qquad 2(s+1)b+2y=r.
\]
Consequently
\[
  c=\frac{s^2+s-1-r}{r^2-1},\qquad
  b=\frac{r-2y}{2(r^2-1)} .
\]
We claim \(c\ge277/500\) and \(b\ge88/625\).

* For the first bound, the difference
  \(s^2+s-1-r-(277/500)(r^2-1)\) at \(r=1911/1000\) is
  \(599756241/10^{12}\). It increases thereafter, since it is
  \(r^4-(1777/500)r^2-r+777/500\) and its derivative is positive there
  and increasing.
* For the second, \(625y\le361\) by \(3y^2\le1\), and
  \(625r-722-176(r^2-1)=(2-r)(176r-273)\ge0\).

Substitution of the two lower bounds into (2) gives
\[
 F\ge596006727249/39062500000000>0.
\]
This contradicts unitarity and proves the theorem.

## Consequences and verification boundary

In the [four-strand HOMFLY classification](four-strand-literature-constraints.md),
the only surviving nonconstant candidates have parameter \(m=0\), up to
mirror image. The [standard determinant formula](../Proofs/FourStrandBurauDeterminant.lean)
gives just two possible normalized Alexander polynomials. Dividing
\(\det(I-B)\) by \((1+t)(1+t^2)t^{(w-3)/2}\) gives one for
\(|w|=1,3\) and \(1-(2-s)^2(2+s)\) for \(|w|=5\), by direct substitution.
In particular the latter would certify a nontrivial knot.
The subsequent [fifth-root reduction](four-strand-fifth-axis.md)
excludes writhe five outright. Thus the unit Alexander case is the
remaining detection problem on four strands. The intermediate
restrictions below use independent arguments.

[FourStrandUnitaryObstruction.lean](../Proofs/FourStrandUnitaryObstruction.lean)
checks the discriminant and folded inequalities from scalar spectral data
(`disc_of_spectrum`, `folded_of_spectrum`) and their incompatibility with
the two trace equations (`incompatible`). The imaginary scalar in
`disc_of_spectrum` is the alternating sum of eigenvalue ratios divided
by \(j\), real because conjugation negates that sum. The complex evaluation,
angle choice, Hermitian forms and passage to spectral data above are paper
arguments. The Lean module does not claim a braid-level writhe theorem.

## The folded word at writhe five

**Intermediate obstruction (paper proof with exact polynomial certificate).**
Mirror if necessary so \(w=5\). In the three-strand group modulo its
center, the folded word is hyperbolic. If it is an \(n\)-th power with
\(n>1\), then \(n=5\). This condition is on the image under folding, so
the original braid need not itself be a power, even modulo its center.
The [integral obstruction below](#removing-the-power-exception-at-all-writhes)
then rules out the fifth power as well.

Write \(t=e^{i\theta}\), \(q=e^{i\theta/2}\), with
\(0\le\theta\le\pi/3\). The Hermitian forms above stay positive since
\(r=2\cos(\theta/2)\ge\sqrt3\). For any odd-writhe three-strand word
\(g\) with writhe \(e\), put
\[
 x_g(\theta)=\operatorname{tr}(B_g)/(2i q^e).
\]
This real continuous function takes values in \([-1,1]\), because the
two unit eigenvalues have product \((i q^e)^2\). It starts at zero
since at parameter one the word acts as a transposition in the
two-dimensional reflection representation. Multiplying by the central
element \(Z=(\sigma_1\sigma_2)^3\) multiplies the matrix by \(t^3\)
and increases writhe by six, leaving \(x_g\) unchanged.

At \(\theta=\pi/3\), \(2x_g\) is an integer. In fact \(i q^e\) is a
sixth root of unity, so \(2x_g\) lies in
\(\mathbb R\cap\mathbb Z[e^{i\pi/3}]=\mathbb Z\).
If \(3\nmid e\), the integer is odd. Reduce modulo two in this ring,
where \(t\) has order three. The two Burau generators fix the vector
\((1,1+t)^\mathsf{T}\) since \(1+t+t^2=0\), and the other diagonal
entry in a basis starting with this vector is the determinant. Thus the
trace reduces to \(1+t^e\ne0\).

Let \(x\) denote this function for the folded word. We will use
\[
 x(\theta)>-1\quad(0\le\theta\le\pi/3),\qquad x(\pi/3)=1/2.    \tag{3}
\]
Here are the exact sign checks establishing (3). Set \(L=iq\),
\(v=-(L+L^{-1})=2\sin(\theta/2)\), \(D=s+1\), and
\[
 A=L^{-4}-L^{-6}-(s^2+s-1)-2L^5 x,
 \qquad s=-L^2-L^{-2}.
\]
Equation (1) gives \(DT=A\), and the standard determinant is \(L^{10}\).
The same discriminant test now requires
\[
 P_x(v)=|A|^4-8D\operatorname{Re}(A^3 L^{-10})+
                 18D^2|A|^2-27D^4\le0.
\]
The [exact expansion script](../scripts/four-strand-unitary-arc.py)
uses \(L^k+L^{-k}\) with recurrence \(C_{k+1}=-v C_k-C_{k-1}\)
to express this reciprocal Laurent polynomial in \(v\) for fixed \(x\).
For \(x=-1\) the degree is 30. All coefficients of
\((1+u)^{30}P_{-1}(u/(1+u))\) are positive, with minimum 304 and
leading coefficient 2601. This covers \(0\le v<1\) and also gives
\(P_{-1}(1)=2601\). At \(v=1\) the values for
\(x=-1,-1/2,0,1/2,1\) respectively are
\(2601,1152,257,-192,-279\). Since \(2x\) is odd at this endpoint,
(3) follows.

Suppose the folded word equals \(Z^m g^n\) with \(n>1\).
Then \(5=6m+ne\), so \(n\) is coprime to six and \(3\nmid e\).
Writing the eigenvalues of \(B_g\) as
\(i q^e e^{\pm i\arccos x_g}\) shows that
\[
 x=i^{n-1}\cos(n\arccos x_g)=\sin(n\arcsin x_g).
\]
The continuous angle \(n\arcsin x_g\) starts at zero, so (3) traps
it strictly between \(-\pi/2\) and \(3\pi/2\) throughout the arc.
At the endpoint it is \(\pm n\pi/6\). The negative choice is
impossible since \(n\ge5\). The positive choice forces \(n<9\), and
\(n=7\) gives sine \(-1/2\). Thus \(n=5\). In this case five divides
\(m\), so the central factor can be absorbed into the root and we have
an actual fifth power with a writhe-one root satisfying \(x_g(\pi/3)=1/2\).

Finally, identify \(B_3/\langle Z\rangle\) with
\(\mathrm{PSL}_2(\mathbb Z)\) via the matrices at \(t=-1\).
Indeed the images of \(\sigma_1\sigma_2\sigma_1\) and
\(\sigma_1\sigma_2\) give the usual generators of orders two and
three, and the braid presentation modulo \(Z\) gives their free product.
Torsion elements are conjugate into a factor and have writhe
\(0,2,3,4\) modulo six. A parabolic fixes a rational slope and hence
is conjugate to a power \(\sigma_1^a\) modulo the center, by sending
that slope to infinity. Now \(a\equiv5\pmod6\), so the power bound
leaves only \(a=5,-1\). The former has root \(\sigma_1\) with
\(x_g(\pi/3)=-1/2\), already excluded. The latter gives
\(x=\sin(\theta/2)=v/2\). But
\[
 P_{2/5}(4/5)=228013751407050884523696/931322574615478515625>0.
\]
This excludes the parabolic case and proves hyperbolicity.

## Removing the power exception at all writhes

**Proposition (paper proof).** For any four-strand knot with Jones
polynomial one, if the folded image in \(\mathrm{PSL}_2(\mathbb Z)\)
is hyperbolic, it is primitive. In particular the fifth-power possibility
above is impossible.

Let \(A\) be the integral folded matrix at \(-1\), and put
\(D(t)=\det(I-B(t))\) for the standard matrix. We first prove
\[
                 \gcd\{(A-I)_{ij}\}=1.                    \tag{4}
\]
Writing \(k=(w+1)/2\), the determinant identity
`unitJones_burauDeterminant_odd_writhe` gives
\[
 (s+1)D(t)=s(s+2)(1+t^w)-(1+t)(t^{-k}+t^{w+k-1}).
\]
This is a Laurent identity since it holds at infinitely many rational
parameters. Differentiating at \(-1\), using \(s=-2\) and \(s'=0\),
gives \(D'(-1)=2(-1)^k\).

At \(-1\) the integral quotient map
\((u_1,u_2,u_3)\mapsto(u_1-u_3,u_2)\) intertwines the standard action
with the folded one by direct inspection of the three generators.
If a prime divides all entries of \(A-I\), then modulo that prime the
image of \(I-B(-1)\) lies in the one-dimensional kernel of this map.
All the two-row minors vanish. Hence all terms in the cofactor expression
for \(D'(-1)\) vanish modulo the prime. The only possible prime is two.
But modulo two the folded generators are distinct transpositions in
\(\mathrm{GL}_2(\mathbb F_2)\) acting on the three nonzero vectors.
The odd-length product is a transposition, excluding two as well.

Suppose now that the projective class of \(A\) is the \(n\)-th power of
a hyperbolic element, \(n>1\). Reduction modulo two forces \(n\) odd,
so we can choose the sign of the lift \(M\) of the root to have
\(A=M^n\). Modulo two \(M\) is a transposition too. Thus its integral
trace \(z\) is even and \(|z|\ge4\). Write \(n=2h+1\). Then
\[
 A-I=M^h(M-I)\left(\sum_{j=-h}^h M^j\right)
     =S_h M^h(M-I).
\]
Indeed \(M+M^{-1}=zI\) gives the scalar sums by the recurrence
\(S_0=1, S_1=z+1, S_{h+1}=zS_h-S_{h-1}\), by multiplying the symmetric
sum by \(M+M^{-1}\). Their absolute values increase strictly from
\(1\) to at least \(3\) and then by induction using \(|z|\ge4\).
This contradicts (4).

## The other folded images

The same discriminant test leaves only the following alternatives after
mirroring to positive writhe. Parabolic exponents refer to conjugacy to
\(\sigma_1^a\) modulo the center.

| Writhe | Elliptic order | Parabolic exponents | Hyperbolic |
| --- | --- | --- | --- |
| 1 | none | 1, −5 | primitive |
| 3 | 2 | −3 | primitive |
| 5 | none | none | primitive |

The [half-twist fold reduction](four-strand-half-twist-fold.md)
identifies the elliptic case with four-strand Burau faithfulness.
It gives detection in that case using the external faithfulness result
specified there.
The [integral Burau classification](four-strand-burau-lattice.md)
gives an isometric normal form for the two negative parabolic cases.
Every other remaining case must have spectral radius greater than one
somewhere on the unit circle.

Torsion follows from the free product description above. For the
parabolic calculation allow \(0\le \theta<\pi/2\), so the Hermitian
forms are still positive. Now \(v<\sqrt2\) and
\(x=-\sin(a\theta/2)\), independent of the central factor. For general
positive odd \(w\), put \(\epsilon=(-1)^{(w-1)/2}\). Replace \(A\) in
the arc test by
\[
 A_w=\epsilon(L^{1-w}-L^{-1-w}-2L^w x)-(s^2+s-1)
\]
and \(L^{-10}\) by \(L^{-2w}\). These substitutions again give
\((s+1)T\) and the inverse determinant by (1).

For each writhe and each of \(x=\pm1\), the script verifies positivity
on \(0\le v\le1/5\) by clearing denominators after
\(v=u/(5(1+u))\). All coefficients are strictly positive. If
\(|a|\ge17\) then \(\theta=\pi/|a|\) gives \(|x|=1\) and
\(v\le\pi/17<1/5\), a contradiction. For the remaining exponents
\(a\equiv w\pmod6\), the script supplies a rational \(v\) with
strictly positive discriminant for each excluded case. It computes
\(-\sin(a\theta/2)\) exactly by the odd sine recurrence with multiplier
\(2-v^2\). Run `python3 scripts/four-strand-unitary-arc.py` to reproduce
all interval and point certificates. These are necessary conditions only.

## Application to full twists of proper powers

Let \(F=(\sigma_1\sigma_2\sigma_3)^4\). It has writhe 12, is pure
and central, and acts by \(t^4 I,t^6 I\) on the two blocks respectively
([matrix calculation](../Proofs/FourStrandRotation.lean)).
Consider a knot represented by \(F^m b^n\) with \(n>1\).
Then \(n\) is odd and the permutation of \(b\) is a four-cycle.
After mirroring to positive total writhe and shifting full twists
between the factors, **Jones polynomial one is equivalent to one of
the following two cases**. All traces in the conditions refer to the
seed \(b\), as identities of Laurent polynomials.

1. Choose \(\eta=\pm1\) with \(n\eta\equiv1\pmod4\). The seed has
   writhe \(3\eta\) and traces \(T_b=-t^\eta, U_b=0\), and
   \(m=(1-n\eta)/4\). The total writhe is three.
2. The seed has writhe five and traces \(T_b=-t^2, U_b=t^3-t^2\).
   Either \((n,m)=(3,-1)\) or \((5,-2)\), with total writhe three
   or one respectively.

In particular **the same seed** works for both powers in case 2.
For example, take \(b=\sigma_2\sigma_1\sigma_3\sigma_2\sigma_1\).
Multiplication of the generator matrices gives the two indicated traces.
The two outputs reduce to the unknot by the reducible case below.

To see necessity, folding sends \(F\) to \(Z^2\), so the projective
folded image is itself an \(n\)-th power. The table excludes hyperbolic
images by primitivity. In the elliptic case the total writhe is three,
and both the folded seed and its power are projectively of order two.
Indeed an infinite-order element cannot have a finite-order power.
The folded traces are zero, since an order-two image is conjugate
modulo the center to the half twist, whose matrix has zero trace.

In the parabolic case the root must fix the same unique rational slope
as its power, so \(n\mid a\). Thus \((w,a,n)=(3,-3,3)\) or
\((1,-5,5)\). In each case the folded word is conjugate to
\(Z\sigma_1^a\), giving total folded trace \(t^3-1\) or
\(t^3-t^{-2}\) respectively.

Write \(X\) for the characteristic polynomial variable.
By (1) and the [characteristic polynomial identity](../Proofs/FourStrandBurauDeterminant.lean)
\(X^3-TX^2-t^wT(t^{-1})X+t^w\), the standard block of the
**total** braid has the following data.

| Folded case | \(w\) | \(T\) | Characteristic polynomial |
| --- | --- | --- | --- |
| elliptic | 3 | \(-t\) | \((X+t)(X^2+t^2)\) |
| \(a=-3\) | 3 | \(-t^2\) | \((X+t^2)(X^2+t)\) |
| \(a=-5\) | 1 | \(-t^2\) | \((X+t^2)(X^2+t^{-1})\) |

Here the seed traces can be recovered without a root-of-unity ambiguity.
At \(t=1\) the standard action on simple roots is the reduced permutation
representation, so the seed eigenvalues are \(-1,i,-i\). These are
simple and so admit continuous local branches for positive real \(t\)
near one. Raising to the odd power \(n\) and scaling by \(t^{4m}\)
gives the three distinct branches in the table. The branch starting
at \(-1\) must go to the negative real branch \(-t^u\), and is thus
\(-t^{(u-4m)/n}\). The other two branches cancel in the seed trace
because their ratio is a continuous \(n\)-th root of \(-1\) starting
at \(-1\). Consequently \((u-4m)/n\) is an integer. Indeed the seed
trace is Laurent, and taking its \(n\)-th power gives the Laurent
identity \(-t^{u-4m}\), so the lowest degrees agree.

For the elliptic row, set \(d_0=(1-4m)/n\). Then the seed writhe is
\(3d_0\) and \(d_0\equiv\eta\pmod4\). Replacing \(b\) by \(F^k b\)
and \(m\) by \(m-nk\) adds \(4k\) to \(d_0\), giving case 1.
For the parabolic rows, \(4m\equiv2\pmod n\) similarly allows
normalization to \(m=-1\) or \(-2\), respectively. Both give
seed writhe five, standard trace \(-t^2\), and folded exponent \(-1\)
modulo the center, hence folded trace \(t^3-t^2\).

Conversely, in case 1 the seed standard eigenvalues are
\(-t^\eta,\pm i t^\eta\), and the folded eigenvalues are opposite.
In case 2 they are \(-t^2,\pm i t^{3/2}\) in the standard block and
\(t^3,-t^2\) in the folded block. These follow from the characteristic
polynomial and determinants. Raising to the indicated powers and
scaling by the twists recovers exactly the table and total folded
traces, hence (1). This suffices by the
[full Jones trace formula](../Proofs/FourStrandJonesTrace.lean).
The classification concerns the coefficient condition. It does not
assert that every braid realizing these traces is Markov trivial.

## Detection for periodic and reducible four-braids

**Corollary (paper proof).** A four-braid counterexample would have to
be pseudo-Anosov. Here the type refers to the braid, with its axis retained.

Use the periodic classification and regular form of reducible braids
in [González-Meneses and Wiest, Lemma 3.1 and §5.1](https://www.numdam.org/article/ASENS_2004_4_37_5_729_0.pdf).
The periodic family rotating about a fixed puncture cannot give a
four-cycle. In the other family the writhe is three times the rotation
exponent, so the bound and odd parity leave only a single rotation or
its inverse. Both destabilize to the unknot.

For a nonperiodic reducible braid, the outermost reduction disks must
contain all punctures in a single orbit of disks by transitivity.
Since each contains two or three punctures, there are two disks of
two punctures each. In regular form the tubular braid is a two-braid,
and there is only one possible nontrivial interior two-braid in this
orbit. Thus, up to conjugacy, the word is
\[
 H^u\sigma_1^v,\qquad H=\sigma_2\sigma_1\sigma_3\sigma_2
\]
where \(H\) interchanges the two parallel pairs. Both \(u\) and \(v\)
are odd since the disks are exchanged and the square acts transitively
on the punctures of each disk. Putting the internal braid in the other
pair is conjugation by \(H\).

Under folding, \(H\) maps to \(\sigma_2\sigma_1^2\sigma_2
=Z\sigma_1^{-2}\) by the braid relation. The folded image is therefore
parabolic of exponent \(a=v-2u\), and \(w=4u+v\). Mirror to \(w>0\).
The table forces \(u=(w-a)/6=1\) since zero is impossible, with
\(v=-1\) or \(-3\).

For completeness, cyclically move the unique \(\sigma_3\) to the end
and destabilize. The resulting three-braid is cyclically equivalent to
\(\sigma_2\sigma_1\sigma_2\sigma_1^v
=\sigma_1\sigma_2\sigma_1^{v+1}\).
Cycle the first letter to the end and destabilize again, leaving
\(\sigma_1^{v+2}\) on two strands. Its exponent is \(1\) or \(-1\),
as required.
