# Which folded braids could occur at writhe five?

Suppose a four-braid closes to a knot with normalized Jones polynomial one.
Mirror to positive writhe \(w\). Let \(g\) be the three-braid obtained
by folding \(\sigma_3\) onto \(\sigma_1\), and write \(a=\sigma_1\),
\(b=\sigma_2\), \(Z=(ab)^3\) in the three-braid group.

The [writhe and unitarity argument](four-strand-unitary-obstruction.md)
leaves \(w=1,3,5\). In the last case the Alexander polynomial would
already certify a counterexample. Here we show the following.

* **An integral test** rules out every writhe-five lift of the six
  three-braids in the eigenvalue subsection of
  [Korzun, Lanina and Sleptsov](https://arxiv.org/abs/2402.02553)
  (KLS). The test and its application to these matrices are Lean theorems.
  A [paper converse](#exactly-which-folded-braids-admit-a-lift-passing-the-slope-test)
  characterizes the folds that admit a knot lift passing the slope test.
* **A signature restriction** rules out even the six *trace polynomials*,
  independently of which folded matrices realize them. It also excludes
  arbitrary signed four-block folded words at writhe five.
* **A bound on the number of runs** excludes a different infinite family.
  After taking out the center and conjugating into alternating form,
  at least three alternating pairs must remain at writhe five. This uses
  a paper proof and an exact polynomial certificate, with no bound on
  exponents or on the length of the four-braid.
* The [second Alexander root](four-strand-alexander-roots.md) gives
  an additional trace inequality in the indefinite part of the circle.
  At writhe five with center exponent three, at least one run must
  have length 21 or more.

## A quadratic form at minus one

Use the column convention of [FourStrandTrace](../Proofs/FourStrandTrace.lean).
At \(t=-1\) the folded matrix \(A\) lies in \(\mathrm{SL}_2(\mathbb Z)\).
Its two generators are
\[
 L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&0\\-1&1\end{pmatrix}.
\]
In coordinates \((u_1-u_3,u_2,u_3)\) the standard block is
\(\left(\begin{smallmatrix}A&0\\v&1\end{smallmatrix}\right)\).
Write \(A=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\)
in this section and \(v=(x,y)\). Set \(M=2-a-d\),
\(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\).

**Theorem.** There is an integer \(h\) with
\[
 (-1)^{(w+1)/2}=vAJv^t-Mh=-bx^2+(a-d)xy+cy^2-Mh.       \tag{1}
\]
In particular for some integer \(r\),
\[
 M\mid r^2+(-1)^{(w+1)/2} b.                            \tag{2}
\]
These formulas work before mirroring as well. The divisibility is valid
even for \(M=0\), when it asserts an equality.

Here is how (1) is computed. Accumulate the word by prepending letters.
Start with \(A=I,v=0,h=0\). Update \(A\) by left multiplication by the
folded generator. Only \(\sigma_3^s\), \(s=\pm1\), changes \(v,h\).
Using the entries before this multiplication, set
\[
 v' = v-s(c,d),\qquad h'=h-s+s(cy-dx).
\]
Let \(T,U\) be the standard and folded traces. The following derivative
identity holds for every word, with no closure hypothesis:
\[
 U'(-1)-T'(-1)=vAJv^t-Mh.
\]
To check it, let \(B\) denote the standard matrix in the displayed
coordinates and \(C\) the folded matrix. For the upper left block and
bottom right entry, differentiation at minus one gives, with
\(e=(1,1)^t\),
\[
 B'_{11}-C'=ev-A(hI+Jv^tv),\qquad B'_{22}=2h-ve.
\]
The upper right derivative is \((I-A)e-2AJv^t\). These three identities
start at zero and are preserved by the signed generator updates above.
Taking traces and using the first-order Jones equation gives (1).
Completing the square with \(r=bx-(a-1)y\) gives
\[
 r^2+b(vAJv^t-Mh)=M(bxy-ay^2-bh)
\]
since \(ad-bc=1\).

[FourStrandFoldedQuadratic](../Proofs/FourStrandFoldedQuadratic.lean)
checks the derivative calculation on arbitrary input columns in
`step_models` and `slope`. The theorems `unitJones_defect` and
`unitJones_square` take the repository's braid knot and coefficient
hypotheses. They use the integer jet evaluator exposed by
[FourStrandProperPowers](../Proofs/FourStrandProperPowers.lean).

### Applying the test

At writhe five (2) requires \(b\) to be a square modulo every positive
divisor of \(M\). Here are the six words \(a^i b^j a^k b^l\) from the
[KLS source, just before the four-block figure](../background/papers/closed-four-braids/source/main-7.tex).
The letters in this notation denote braid generators again.

| \((i,j,k,l)\) | matrix rows | \(M\) | divisor | required square residue |
| --- | --- | ---: | ---: | ---: |
| −5, 2, 6, 2 | (−111,61), (20,−11) | 124 | 31 | 30 |
| −2, −1, 1, 7 | (20,−3), (−13,2) | −20 | 5 | 2 |
| −2, −1, 3, 5 | (24,−5), (−19,4) | −26 | 13 | 8 |
| −2, 2, 3, 2 | (−21,13), (8,−5) | 28 | 7 | 6 |
| −1, 1, 2, 3 | (−7,3), (2,−1) | 10 | 5 | 3 |
| −2, 2, 1, 4 | (−7,3), (2,−1) | 10 | 5 | 3 |

None of these residues is a square. The Lean theorem
`not_unitJones_of_kls` computes the entries from the six exponent
tuples and needs only the two diagonal entries and upper right entry
to match. The obstruction extends to conjugate folded matrices on
paper since \(vAJv^t\) changes by an integral unimodular substitution
under conjugation in \(\mathrm{SL}_2(\mathbb Z)\). It does not by itself
exclude other matrices with the same trace.

### Exactly which folded braids admit a lift passing the slope test?

The following converse is for the *first derivative only*. It identifies
what information is lost on passing from a four-braid to its fold.

Fix any three-braid \(g\) of odd writhe \(w\), put
\(\epsilon=(-1)^{(w+1)/2}\), and let \(A,M\) be as above.
There exists a four-braid folding to \(g\) in the braid group, with
knot closure and \(U'(-1)-T'(-1)=\epsilon\), **if and only if**
\[
             vAJv^t\equiv M+\epsilon\pmod{2M}
             \quad\text{for some }v\in\mathbb Z^2.         \tag{3}
\]
Read congruence modulo zero as equality. The doubled modulus matters
because \(h\) cannot be chosen independently of \(v\).

Indeed the triples have the product rule
\[
 (A,v,h)(C,u,k)=(AC,vC+u,h+k-vCJu^t).
\]
It is associative by \(CJC^t=J\) and agrees with the generator
updates. It follows that
\[
                h\equiv x+y+xy\pmod2.
\]
The right side is the indicator of a nonzero row over
\(\mathbb F_2\), invariant under invertible matrices, with polarization
\(vJu^t\). This proves the parity rule by checking the generators.

Conversely, for fixed fold \(g\) every such pair \((v,h)\) occurs.
Embedding \(g\) on the first three strands gives \((A,0,0)\).
The kernel element \(\sigma_3\sigma_1^{-1}\) gives
\((I,(0,-1),-1)\). Conjugating by embedded three-braids supplies a
second generator with independent row forming an integral basis with
the first (use the half twist). Their commutator has zero row and
last coordinate \(\pm2\) by the product rule. Thus products and powers
in the kernel supply every row and every last coordinate of the right
parity. Append them to the embedded braid.

Modulo two the folded matrix is a transposition, so \(M\) is even.
An odd slope forces \(vAJv^t\) odd, hence \(v\ne0\) modulo two and
\(h\) odd. Conversely (3) lets us take odd \(h\) with
\(vAJv^t-Mh=\epsilon\), and the row is automatically nonzero modulo
two. The closure is a knot: the standard matrix modulo two has square
with bottom left row \(v(A+I)\ne0\), since otherwise
\(vAJv^t=vJv^t=0\) modulo two. At that parameter the standard block
is the reduced permutation action (\(-1=1\) in characteristic two).
An odd permutation in four letters whose square acts nontrivially must
be a four-cycle. This proves both directions.

For \(M\ne0\) there is a one-variable local test for (3). For every
prime dividing \(M\), choose a basis for the row variables in which
the first coefficient \(u\) of the quadratic form is a unit at that
prime. If this is impossible, (3) fails. It suffices to try the two
coordinate rows and their sum. Then require

* at each odd prime \(p\mid M\), \(u\epsilon\) is a square modulo \(p\),
* at two, \(u(M+\epsilon)\equiv1\pmod4\) if \(M\equiv2\pmod4\),
  and \(u(M+\epsilon)\equiv1\pmod8\) if \(4\mid M\).

To see sufficiency and necessity, in the chosen unimodular basis write
the form as \(uX^2+2b_0XY+c_0 Y^2\), using even trace. Multiplying
by \(u\) gives
\[
 (uX+b_0Y)^2+\delta Y^2,\qquad
 \delta=1-(\operatorname{tr}A/2)^2=M(4-M)/4.
\]
At odd primes the second term vanishes modulo the required prime
power. At two, if \(M\equiv2\pmod4\), then \(\delta\equiv1\pmod4\)
and an odd sum must be one modulo four. If \(4\mid M\), then
\(8\mid\delta\) and an odd sum must be one modulo eight. Conversely
one can set \(Y=0\) locally. An odd-prime unit square lifts one digit
at a time because its root has invertible double. At two, a root modulo
\(2^k\) for \(k\ge3\) lifts by adding zero or \(2^{k-1}\), which
toggles the next square bit. Combine the local rows in the original
basis by the Chinese remainder theorem.

For an example of the limitation, take
\(g=Z^2 a b^{-2} a b^{-2} a b^{-6}\). Its matrix has rows
\((101,15),(74,11)\), and \(v=(-9,-1), h=3\) gives slope
\(-331+330=-1\). Thus a knot lift passing the first-order test exists.
Yet **no lift has unit Jones polynomial**. In the notation of the arc
test below, at \(2\sin(\theta/2)=4/5\), direct matrix multiplication
gives normalized folded trace \(81523568/1220703125\), and the
scaled discriminant is greater than 1000, violating unitarity.

## The signature fixes the center up to two choices

Suppose the folded image modulo its center is hyperbolic, as it must
be for \(w=5\) by the [folded image table](four-strand-unitary-obstruction.md#the-other-folded-images).
Up to conjugacy write
\[
 g= Z^m a^{p_1}b^{-q_1}\cdots a^{p_j}b^{-q_j},\qquad p_i,q_i>0.
\]
Indeed, in \(B_3/\langle Z\rangle=C_2*C_3\) with generators
\(X=aba,Y=ab\), cyclic reduction gives consecutive pairs \(Y^{\pm1}X\).
They are \(a\) or \(b^{-1}\), and hyperbolicity requires both.
Let \(P=\sum p_i,Q=\sum q_i\), so \(w=6m+P-Q\).

**Proposition (paper proof).** We have \(|2m-w|=1\). In particular

| \(w\) | possible \(m\) | corresponding \(Q-P\) |
| --- | --- | --- |
| 1 | 0, 1 | −1, 5 |
| 3 | 1, 2 | 3, 9 |
| 5 | 2, 3 | 7, 13 |

First, the knot signature vanishes. The Alexander polynomial from the
writhe bound is one or \(1-(2-s)^2(2+s)\), with \(s=t+t^{-1}\).
The latter has just two simple zeros on the open upper semicircle:
\((2-s)^2(2+s)\) goes from zero to a maximum greater than one at
\(-2/3\) and back to zero on \([-2,2]\). For a Seifert matrix \(V\)
the signature of \((1-t)V+(1-\bar t)V^t\) starts at zero near \(t=1\)
since the leading Hermitian term is a multiple of \(i(V-V^t)\).
It can jump by at most two at each simple zero of the determinant
(see [Conway's survey](https://www.unige.ch/math/folks/conway/articles/LevineTristramSurvey.pdf)).
Thus at \(-1\) its absolute value is at most four. The form \(V+V^t\)
is even unimodular since the Alexander polynomial is one at \(-1\).
Its signature is a multiple of eight, proving the assertion.

Next, the signature changes by at most one on folding. We spell out
the signed version of the checkerboard comparison in
[Feller, §2 and proof of Theorem 1](https://pure.mpg.de/pubman/item/item_3117726_1/component/file_3117727/Feller_A%2Bsharp%2Bsignature_oa_2018.pdf).
Shade with unbounded region white. Use variables for the white regions
in the gap between strands two and three, one per interval between
successive middle crossings cyclically, and one variable for the
innermost region. Take the unbounded variable to be zero.
Each outer crossing of sign \(s\) contributes \(s\) times the square
of the difference between the gap variable and its adjacent end
variable (zero or innermost). Each middle crossing contributes \(-s\)
times the squared difference of the two consecutive gap variables.
The Gordon–Litherland correction subtracted from the form signature is
the signed sum of the outer crossings. These rules follow from the
local checkerboard signs, with both signs reversed at a switched
crossing and the type unchanged. In the folded three-braid the form
is the restriction obtained by setting the innermost variable to zero,
with the same correction. The original form is nonsingular because the
knot determinant is one. The restriction is nonsingular because the
two-component folded link has nonzero determinant
\(|\det(I-A)|\) by the three-strand Burau formula at minus one
(the factor \(1+t+t^2\) is one there). So the signatures differ by
exactly one by a one-dimensional Schur complement.

Finally compute the folded signature directly in the normal form.
Without central factors, the form is a positive cycle Laplacian with
positive diagonal additions at the \(a\)-runs, hence positive definite
of rank \(Q\), with correction \(P\). Inserting \(Z=(aba)^2\)
splits a gap variable into three consecutive variables \(x,y,z\),
with old incident terms distributed to the two ends. The new terms are
\[
 x^2-(x-y)^2+2y^2-(y-z)^2+z^2=2y(x+z).
\]
For \(Z^{-1}\) they are the negative. Eliminate a hyperbolic plane on
\(y,x+z\), which leaves the old terms restricted to \(z=-x\).
This follows by absorbing all terms divisible by \(x+z\) into a shift
of \(y\). With all insertions made in one interval, eliminating each
plane leaves just possible sign flips in the cycle edge differences.
The form is still positive definite, since a zero forces a variable at
a positive diagonal addition to vanish and then every variable around
the cycle to vanish. The correction increases by \(4m\). Thus the
folded signature is \(Q-P-4m=2m-w\), proving the proposition.

### All signed four-block folded words

Suppose \(w=5\) and \(g\) is conjugate to \(a^i b^j a^k b^l\) for
arbitrary integers. If all exponents are nonnegative then the length
is five. In the free product the cyclically reduced syllable length
is at most ten, whereas the required normal form has syllable length
\(2(P+Q)\ge18\). Otherwise the following order argument gives \(m\le1\).

Lift the action of \(L,R\) on real projective lines to increasing
maps of the real line commuting with unit translation. Use
\((\sin\pi t,\cos\pi t)\) and choose the lifts fixing the lifts of
their respective fixed lines. Each generator moves points weakly
forward by less than one, as seen by shearing continuously from the
identity. These lifts satisfy the braid relation (both sides take
\(0\) to \(1/2\)) and \(Z\) translates by one. The alternating part
of the normal form has a fixed point since both \(a,b^{-1}\) map
\([0,1/2]\) into itself. Thus some point is translated by exactly
\(m\) under the original lift, also after conjugation.

Cyclically arrange the four blocks so one negative block is last.
Replacing all negative blocks by identities increases the resulting
map pointwise. After merging equal letters the new product has at
most two blocks of different generators, or three blocks with identical
first and last generators. The latter is conjugate to a two-block
product. A positive two-block product moves every point by less than
two, and so does its conjugate since the conjugating lift commutes
with translation by two. This contradicts \(m\ge2\).

### Even the KLS trace polynomials are excluded

For a hyperbolic folded word the span of \(U(t)\) is \(P+Q\).
Indeed after \(t=-u\), the alternating generators have matrices
\[
 \begin{pmatrix}u&1\\0&1\end{pmatrix},\qquad
 \begin{pmatrix}1&0\\1&u^{-1}\end{pmatrix}.
\]
All terms have degrees between \(-Q\) and \(P\), and the two constant
diagonal paths attain the endpoints without cancellation. The central
factor just multiplies by \((-u)^{3m}\). Also
\(\operatorname{sign} U(-1)=(-1)^m\).

In the order of the six rows above the spans are \(13,9,9,7,5,5\).
One can check these by cyclic reduction with \(a=Y^2X,b=XY^2\):
the reduced alternating strings, writing \(B=b^{-1}\), are
\[
 B^5aBa^4Ba,\quad BaBa^6,\quad Ba^3Ba^4,\quad
 B^2aBaBa,\quad B^3a^2,\quad B^3a^2.
\]
The four negative traces at minus one would require \(m=3\) and
hence span at least 15. The other two would require \(m=2\) and
\((P,Q)=(1,8)\). But \(LR^{-8}\) has trace ten, whereas those
examples have traces 22 and 28. This proves exclusion at the level
of Laurent traces, independently of the quadratic test.

## At least three alternating pairs at writhe five

**Proposition (paper proof with exact arithmetic).** In the normal
form above, \(w=5\) requires \(j\ge3\). In particular the span of
the folded trace is at least 13 for \(m=2\) and at least 19 for
\(m=3\). This restriction concerns words *after* taking out the center.
The signed four-block argument does not by itself give it.

Suppose there are at most two pairs. Write the alternating part as
\(a^p b^{-q}a^r b^{-s}\), with \(p,q>0\) and either \(r,s>0\)
or \(r=s=0\). Put \(P=p+r,Q=q+s,N=P+Q,D=Q-P\).
Thus \(D=7\) or \(13\). We use the
[unitary arc test](four-strand-unitary-obstruction.md#the-folded-word-at-writhe-five)
on \(0\le\theta<\pi/2\). Put
\[
 \lambda=(\pi+\theta)/2,\quad v=2\sin(\theta/2),\quad
 G=1/(4-v^2),\quad H=1-G,\quad E=i^{-D-1}.
\]
Here \(E=1\) for seven and \(-1\) for thirteen. The central factor
cancels from \(x=U/(2i e^{5i\theta/2})\), giving
\[
 x=E\left[G\cos(D\lambda)+H\cos(N\lambda)
 -8GH\sin(p\lambda)\sin(q\lambda)\sin(r\lambda)\sin(s\lambda)\right].     \tag{4}
\]

For a derivation, divide both positive generator matrices by
\(e^{i\lambda}\) to make them special unitary in the folded Hermitian
form. The resulting matrices are \(\cos\lambda I+i\sin\lambda S\)
and \(\cos\lambda I+i\sin\lambda T\), where \(S,T\) are twice
the respective exceptional line projectors minus identity.
The squared overlap of the two lines is \(G\) by the tridiagonal
form. Hence \(S^2=T^2=I\) and \(\operatorname{tr}(ST)/2=2G-1\).
Grouping the two positive runs together and the two negative runs
together gives half-trace \(G\cos(D\lambda)+H\cos(N\lambda)\).
Undoing the grouping changes only the term with all four sines, by
\(\operatorname{tr}(STST-I)/2=2(2G-1)^2-2=-8GH\).
Undoing the scalar normalization yields (4). In particular the order
within each of the pairs \((p,r)\), \((q,s)\) is immaterial for this test.

### Bounding the exponents by varying the angle

For \(D=7\), choose any angle with \(N\lambda/\pi\) an odd integer.
Then \(\cos(Q\lambda)=-\cos(P\lambda)\) and
\[
 |\cos(P\lambda)|=k=\sqrt{(1-\sin(7\theta/2))/2}.
\]
Each same-generator sine pair in (4) has absolute value at most
\((1+k)/2\) by the product-to-sum identity. Consequently
\[
 x\le G(1-2k^2)-H+2GH(1+k)^2
    =1-2(1-G(1+k))^2.                                    \tag{5}
\]
For \(D=13\), instead choose any angle with \(n\lambda/\pi\)
integral for any one positive run length \(n\). The four-sine term
vanishes, so
\[
 x\le 1-G(1-\sin(13\theta/2)).                            \tag{6}
\]

The [exact certificate](../scripts/four-strand-folded-runs.py) proves
that (5) contradicts the discriminant test on \(0.58\le v\le0.82\),
and (6) does so on \(0.71\le v\le0.82\). These intervals contain the
images of \(0.19\le\theta/\pi\le0.265\) and
\(0.235\le\theta/\pi\le0.265\), respectively. The inclusions follow
already from \(3.14<\pi<22/7\) and the cubic lower and quintic upper
Taylor bounds for sine on \([0,1]\).

Thus for seven, \([238N/400,253N/400]\) contains no odd integer,
forcing \(N<54\). For thirteen, \([247n/400,253n/400]\) contains
no integer, forcing each positive run length \(n<67\).
Both deductions use the length of the interval and include its endpoints.

### Certificate details

Run `python3 scripts/four-strand-folded-runs.py`. All arithmetic is
rational. The code obtains the polynomial \(P_x(v)\) from the arc
test by interpolation at five integer values of \(x\), sufficient
because it has degree at most four in \(x\) and degree at most 30
in \(v\) by the Laurent formula.

* Divide the indicated intervals into hundredths \([l,h]\).
  For (5), \(k\) increases since \(7\theta/2\) stays between
  \(\pi/2\) and \(3\pi/2\). Use \(G(h)\) and round \(k(h)\)
  upwards to the next ten-thousandth, checking \(G(h)(1+k)<1\)
  with the rounded bound. For (6) use \(G(l)\) and the larger endpoint
  sine, since \(13\theta/2\) stays between \(\pi\) and \(2\pi\).
  These angle ranges follow from the same elementary sine bounds.
* With resulting upper bound \(B\), verify strict positivity of
  \(P_x(v)\) on \([l,h]\times[-1,B]\). Substitute
  \(v=(l+hu)/(1+u), x=(-1+Bz)/(1+z)\) and check every coefficient
  after multiplication by \((1+u)^{30}(1+z)^4\) is positive.
  The leading coefficients cover endpoints at infinity.
* Use the integer interval exclusions and \(p\ge r,q\ge s\).
  The remaining 410 and 3727 tuples respectively are each excluded
  by a rational value of \(v\) with \(v^2<2\). The code uses
  \(2\cos\lambda=-v\) and product-to-sum in (4), so evaluation
  involves no numerical trigonometry.

This leaves primitive hyperbolic folded words with more alternating
pairs at writhe five, and the unit Alexander cases at lower writhe.
