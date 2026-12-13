# The annular bracket at the determinant evaluation

Let \(D\) be an annular knot meeting a radial cut in \(W=2r+1\)
points. Use the [normalized annular bracket](jones-periodic-annulus.md#the-annular-polynomial)
\(P_D(A,z)=zR_D(t,z^2-2)\), where \(q=A^{-2}\) and \(t=q^2\).
Put
\[
           F_D(x)=R_D(-1,-x-x^{-1})\in\mathbb Z[x^{\pm1}] .
\]
This is symmetric and \(F_D(1)=V_D(-1)\). Write \(D_n\) for the
cyclic lift. We allow all orientations at the cut, all internal
maxima and minima, and arbitrary knotting in the cut tangle.

**Norm formula (paper proof).** For every \(n>0\) with connected lift,
\[
                     F_{D_n}(x^n)=\prod_{\xi^n=1}F_D(\xi x).       \tag{1}
\]
In particular the degree in \(x\) is **unchanged** on passage to a
lift. The equality retains the entire annular polynomial at this
evaluation. It also holds for disconnected lifts if the left side
is defined directly by \(P_{D_n}/z\) at the same choice of \(A\).

**Stabilization (paper proof).** Suppose \(r\ge1\) and \(F_D=1\).
Specialize the normalized single-copy tangle to \(q=i\).
All its standard [block matrices](jones-periodic-traces.md#the-annular-trace)
satisfy
\[
              B_j^{r+1}=B_j^r,\qquad
       \operatorname{rank} B_j^r=\begin{cases}
                    0 & j<r,\\1 & j=r .
                   \end{cases}                                    \tag{2}
\]
The bound is linear in the cut width, even though the dimensions
grow exponentially. At \(q=1\) the same result holds under the
single hypothesis of winding one.

## Applications

1. **Every quotient has determinant one.** If \(V_{D_n}=1\)
   then \(F_D\) is a unit modulo \(x^n-1\) over the integers.
   Indeed the determinant of multiplication by \(F_D\) there is
   (1) at \(x=1\). Each subproduct over \(\xi\) of given order
   is an integer. In particular every \(d\mid n\) gives
   \(V_{D_d}(-1)=\pm1\), necessarily \(+1\) by the knot congruence
   \(V(-1)\equiv1\bmod4\) from value and derivative at one.
   For a divisor \(d=2,3,4,6\) one even has
   \(F_D(x)\equiv1\bmod(x^d-1)\). For orders 1 and 2 use the
   signed evaluations just proved. For orders 3, 4 and 6 the
   arguments \(s=-x-x^{-1}\) are respectively \(1,0,-1\), and
   the order products are squares giving values \(\pm1\).
   At \(s=1\) compare with \(s=-2\) modulo three, and at \(s=-1\)
   compare with \(s=2\) modulo three. At \(s=0\) use that
   \(R_D(-1,s)-1\) vanishes at both \(\pm2\), hence is divisible
   by \(s^2-4\). This gives \(+1\) in each applicable case.
2. **Descent from a core polynomial.** If a single connected lift
   has the annular bracket of a core, then \(F_D=1\), by degree
   preservation and the sign at 1. This applies in particular to
   the [large-period range](jones-periodic-traces.md) of ordinary
   Jones one. Conversely \(F_D=1\) gives the same specialization
   for every connected lift. It forces winding one: modulo two
   the annular evaluation at \(t=-1\) agrees with \(t=1\), where
   the [winding formula](jones-periodic-annulus.md#the-annular-polynomial)
   has leading coefficient of magnitude one in degree the absolute
   winding, in the variable \(z\).
3. **Contact at two points.** If \(F_D=1\) and \(V_{D_n}=1\),
   then for \(r\ge1\)
   \[
         (t^2-1)^{\lceil n/r\rceil}\ \mid\ \det(I-B_r).             \tag{3}
   \]
   Even without \(F_D=1\), winding one suffices for the factor
   at \(t=1\). This tests the period using the base alone.
   If the polynomial on the right is nonzero this gives a numerical
   upper bound on the period. For \(r=1\) one recovers the contact
   at \(-1\) in the [three-string determinant argument](jones-periodic-three-determinant.md)
   when the scalar vanishes at that evaluation.
   At \(+1\) the [linking formula](jones-annular-linking.md)
   also gives the first possible coefficient of the difference
   for periods divisible by \(r\), or by any number of copies
   reducing the matching to one through string.

## A tensor at zero loop value

Use a binary basis for each strand, indexed by occupation 0 or 1.
At \(q=i\) take the cup and cap
\[
         U=|10\rangle+i|01\rangle,\qquad
         V=\langle01|-i\langle10| .
\]
The two straightening identities hold and \(VU=0\). Use
\(I+iUV\) for a positive crossing and \(I-iUV\) for its inverse,
before restoring the scalar crossing and writhe phases. This is
the [binary tensor convention](../Proofs/TemperleyLiebZeroTensor.lean)
with the occupied bit called 1 here (complement the bits there
and use \(a=-i\)). Write \(T\) for the normalized endomorphism
on \(W\) bits. It preserves the occupation number, with degree
blocks \(T_j\) in this section only. Define
\[
                      \tau_T(x)=\sum_{j=0}^W(-x)^j\operatorname{tr} T_j .
\]
Weight a vacant bit by \(i x^{-1/2}\) and an occupied bit by
\(-i x^{1/2}\). These weights have product one and sum
\(z=i x^{-1/2}(1-x)\). The resulting weighted trace is precisely
annular closure with this \(z\). One verification is to use the
generic cup \( |10\rangle-q^{-1}|01\rangle\) and cap
\(\langle01|-q\langle10|\), specializing at \(q=i\)
for the displayed cups. This generic family has loop value
\(-q-q^{-1}\). The trace is cyclic on the diagram algebra and
on disjoint cap pairs with identity elsewhere it is the product
of the loop values and the unused strand weights \(z\). These
tests determine the trace generically by the
[triangular block argument](jones-powers-blocks.md#generic-blocks-and-full-twist),
hence also after specialization. Only the diagram matrices are
needed in this verification, with crossings expanded separately.
Consequently
\[
                   F_D(x)=(-1)^r x^{-r}\frac{\tau_T(x)}{1-x}.      \tag{4}
\]

Identify the occupation basis with the exterior algebra of
\(\mathbb C^W\), wedging the occupied basis vectors in increasing
order. First change basis at every width by the diagonal factor
\(\prod_{j\text{ occupied}} i^{j-1}\), with positions starting at
one. The unphased crossing on positions \(j,j+1\) is now the
exterior action of the ordinary linear transformation with block
\(\left(\begin{smallmatrix}2&-1\\1&0\end{smallmatrix}\right)\):
check the two single occupations directly, with empty and full
occupations fixed. The negative crossing uses the inverse.

**Claim.** In this basis \(T\) is a limit of endomorphisms
\(\alpha\bigwedge G\), meaning the same scalar \(\alpha\)
times the full exterior action of a \(W\)-square matrix \(G\).
No nonsingularity of the tangle blocks is required.

To see this, a cup from width \(b\) to \(b+2\) becomes, up to
a nonzero common scalar,
\[
                (\bigwedge C)J_b,\qquad
      J_b(\omega)=\omega\wedge e_{b+1},
\]
for a rectangular linear map \(C:\mathbb C^{b+1}\to\mathbb C^{b+2}\).
Its first \(b\) columns insert the unaffected positions and its
last column is the sum of the two new basis vectors. Indeed
the gauge change contributes one minus sign per occupied position
to the right, exactly the wedge reordering sign. A cap is likewise
\(J_b^{\mathsf T}\bigwedge B\) up to scalar, with the difference
of the two removed coordinate functionals as the last row of
\(B\). The transpose here is in the subset bases.

Induct on a decomposition into individual events, splitting at
returns to the original width. Products of such limits are again
such limits. For a first excursion to width \(W+2\), the interior
endomorphism has the claimed form by induction, so it suffices to
handle
\[
   J_W^{\mathsf T}\bigwedge
       \begin{pmatrix}G&b\\ c&h\end{pmatrix}J_W
                   =h\bigwedge(G-bc/h)
\]
for scalar \(h\ne0\), by the bordered minor formula. At \(h=0\)
take a limit. For a first excursion to width \(W-2\), the middle
expression with \(b=W-2\) is instead
\(J_b(\bigwedge G)J_b^{\mathsf T}\). This is
\(\lim_{\epsilon\to0}\epsilon\bigwedge(G\oplus\epsilon^{-1})\),
since exactly the subsets containing the last index survive.
The exterior maps on the two sides are rectangular and simply
compose with these linear maps. This proves the claim without
rearranging the tangle.

For \(T=\alpha\bigwedge G\), \(\tau_T(x)=\alpha\det(I-xG)\).
Hence
\[
                     \tau_{T^n}(x^n)=\prod_{\xi^n=1}\tau_T(\xi x)
\]
by factoring \(I-x^nG^n\). This polynomial identity persists
under limits. The normalized tangle of the lift is \(T^n\).
Insert (4) and use \(\prod\xi=(-1)^{n-1}\) and
\(\prod(1-\xi x)=1-x^n\) to obtain (1).

## Stabilization without a dimension-sized exponent

Suppose \(F_D=1\). Then \(\tau_T(x)=(-1)^r x^r(1-x)\) and
\(\tau_T(-1)=2\). For a matrix of variables \(Y\) there is a
\(W\)-square matrix \(K\) such that
\[
           \operatorname{tr}\big(T\bigwedge(I+Y)\big)
                                      =2\det(I+K Y).               \tag{5}
\]
Indeed for an approximant \(\alpha\bigwedge G\) with nonzero
ordinary trace, divide the corresponding left side by its trace.
The result is \(\det(I+K Y)\) with \(K=(I+G)^{-1}G\). The coefficients
linear in \(Y\) recover all entries of \(K\), so they converge
and the identity passes to the limit. Taking \(I+Y=-x I\) in
(5) shows
\[
                \det(I-(1+x)K)=(-1)^r x^r(1-x)/2.
\]
Thus \(K\) has generalized eigenspaces of dimensions \(r,r,1\)
at \(0,1,1/2\), respectively.

For an endomorphism \(B\) of an \(s\)-dimensional space write
\(C_j(B)\) for the complementary exterior action on degree \(j\):
for invertible \(B\) this is \((\det B)\bigwedge^j B^{-1}\).
It is polynomial by complementary minors, equivalently the transpose
of \(\bigwedge^{s-j}B\) in the wedge pairing into the top degree.
It reverses products. Write \(C(B)\) for the sum over degrees.
The same approximants give
\[
                        T=2(\bigwedge K) C(I-K).                  \tag{6}
\]
Indeed \(I-K=(I+G)^{-1}\) before taking limits. Both factors
respect the exterior tensor product on invariant direct summands,
by the invertible formula and polynomial continuation.

On the generalized zero space, \(K^r=0\) and \(\det(I-K)=1\).
Thus the product of the two factors without the 2 in (6), raised
to power \(r\) or any higher power, projects onto exterior degree
zero. On the generalized one space, \((I-K)^r=0,\ \det K=1\)
so instead it projects onto top degree. On the remaining line
the product is \(1/2\) on both occupations. The global 2 cancels
that scalar. Therefore \(T^r=T^{r+1}\) has rank two, one dimension
in each of degrees \(r,r+1\).

For the version at \(q=1\), use the same binary model with the
generic cup and cap above. The crossings with phase removed act
by ordinary swaps, so only the matching matters up to scalar.
In the infinite lift of a winding-one curve, record successive
seam crossings by their signed steps in the layer index. Orient
for net step \(+1\) per turn. There are \(r\) negative steps per
turn. No consecutive segment can drop more than \(r\), since full
turns add positively and a remainder uses at most \(r\) negative
steps. Thus in \(r\) layers no string runs backwards across the
stack: such a string would cross the two exterior seams and
every inner seam with a net drop of \(r+1\) from outside to
outside. Net flow one gives just one through string, and a closed
component inside would contradict the infinite lift being a line.
The tensor of this matching has rank at most two, supported in
degrees \(r,r+1\), by cutting the one through string. Equivalently
permute endpoints until both cap systems are consecutive.
The winding formula gives \(P_{D_k}(1,z)=z\) for every \(k\),
so on these two degrees the trace of every positive power is one.
It follows that \(T^r=T^{r+1}\) with rank one on each of them:
the image on each is one-dimensional and \(T\) acts there by 1.

For either specialization the standard module with \(j\) pairs
embeds in occupation \(j\): send a state to its cup tensor with
all unpaired ends vacant. Decreasing the number of unpaired ends
gives zero because a cap kills two vacant bits. Independence
follows by lexicographic leading occupations, preferring occupied
on the left. The set of left arc endpoints specifies the state,
since any non-left endpoint closes the most recent open arc if
there is one. Thus \(B_j^r=B_j^{r+1}\) and all lower \(j\)
give zero at that power. At \(j=r\) the rank must be one by
the trace formula for the annular bracket of \(D_r\), which is
\(z\) at the specialization by (1) or winding. This gives (2).

## Proof of contact

Work analytically near either point of (2) using the local
coordinate \(t\), choosing \(A\) on the corresponding branch.
All entries are regular. In block \(r\) there is a simple root
\(\lambda\) equal to 1 at the point, and the complementary
spectral subspace varies analytically by the simple-root projector.
On this complement, and on every other block, the \(r\)-th
matrix power vanishes at the point. Thus every corresponding
eigenvalue has order at least \(1/r\), by bounding its \(r\)-th
power by the matrix norm. The ordinary Jones trace is a sum
of the traces of \(n\)-th powers with Laurent weights
\([W+1-2j]/[2]\), regular even at \(q=i\) by cancellation
in the quantum integers. The weight for block \(r\) is one.
Therefore \(1-\lambda^n\) vanishes to order at least
\(\lceil n/r\rceil\), as do \(1-\lambda\) and \(\det(I-B_r)\).
The determinant is integral Laurent in \(t\): all powers are
knot closures by winding one, so the trace of each power is
integral Laurent in \(t\) by triangularity of the annular
expansion. Apply Newton identities and use integrality of the
original matrix coefficients in \(A\). Monic division after a
monomial shift gives (3).


## A single Fox determinant for computing the base

Here is a way to compute \(F_D\) without forming the standard
blocks. Number the live colors in the order of the strands.
Start with independent colors \(a\) at the cut. For a positive
crossing replace the corresponding pair \((s,t)\) by
\((2s-t,s)\), and use the inverse for a negative crossing.
Every cup introduces a fresh variable twice, all these variables
together denoted \(b\). Every cap records the difference of the
two colors as a constraint and deletes the pair. If there are
\(k\) cups there are \(k\) constraints. Write the output colors
and the recorded constraints in rows as
\[
           \begin{pmatrix}G&B\\ C&H\end{pmatrix}
                          \begin{pmatrix}a\\ b\end{pmatrix}.
\]
Then
\[
         F_D(x)=\pm \frac{x^{-r}}{1-x}
                  \det\begin{pmatrix}I-xG&-x B\\ C&H\end{pmatrix}. \tag{7}
\]
Choose the sign giving value \(1\bmod4\) at 1 for the knot.

For a proof take the exterior action of this full matrix, with
all \(k\) extra inputs and outputs required occupied. At every
stage keep the live coordinates first, then the saved constraint
coordinates and the unused variables. At a cup move its occupied
variable up to the live part and use the rectangular map \(C\)
of the cup calculation above. At a cap move the difference
coordinate out of the live part and require occupancy. This
projection can be postponed to the end as later operations do
not use that coordinate. All permutations among the required
occupied coordinates give only fixed signs. Thus a minor with
the same subset \(J\) of ordinary inputs and outputs, together
with all extra rows and columns, gives the corresponding diagonal
entry of \(T\) up to a common phase. Expanding the identity rows
in (7) gives precisely the sum of these minors with weights
\((-x)^{|J|}\). The phase has modulus one and the two polynomials
are real and nonzero by the knot evaluation, so (4) gives (7).

The [checker](../scripts/jones-annular-determinant.py) uses integer
elimination and interpolation at \(W\) points, then Newton sums
on the polynomial \(x^{\deg F_D} F_D(x)\) for the desired lift.
Its tests compare with separate diagram contractions at small
widths, including excursions in both directions. For example,

~~~sh
python3 -S scripts/jones-annular-determinant.py --self-test
python3 -S scripts/jones-annular-determinant.py 3 '[["cup",3],2,-3,["cap",4],1]' --period 3
~~~

The second example has \(F_D(x)=2(x+x^{-1})-3\). Although it
has determinant one downstairs, the norm gives \(25\) at \(x=1\)
for its threefold lift.

## Sharpness

At width \(2r+1\), cap off inputs 1 and 2, put a cup at the
last two outputs and join the others in order. The closure is
one crossingless essential circle: follow the odd positions
in one direction and the even positions in the other. Through
power \(j\le r\), the stack simply caps the first \(2j\) inputs
in adjacent pairs and the last \(2j\) outputs likewise, leaving
\(2r+1-2j\) through strands. At \(j=r-1\) the action on the
block with three free ends is nonzero even at loop value zero:
use a state whose \(r-1\) pairs start in positions
\(2,4,\ldots,2r-2\). The seam is a path with no internal circle,
and no free ends are lost. At power \(r\) that block vanishes.
Thus (2) cannot in general start at a smaller exponent.
