# An odd-rate obstruction to constant Jones lines

At each of the \(n\) distinct nonzero crossing labels of the
[Seifert graph formula](jones-seifert-flow.md) allow an integral
number of antiparallel full twists. Work with a line
\[
            m_i=m_i^0+2s a_i,\qquad s\in\mathbb Z,
\]
in the signed writhe totals. Assume it is nonconstant and
divide out the gcd of the rates if necessary. Let
\(O=\{i:a_i\text{ odd}\}\), \(d=\dim\langle O\rangle>0\)
in the binary dual space, and choose **any** independent
basis \(B\subseteq O\) of this span.

**Theorem (paper).** If the Jones polynomial is constant
at infinitely many parameters with the same target, the
oriented smoothing of one crossing from each label in \(B\)
has **determinant zero**, at every parameter. In particular:

* The odd-rate labels cannot span the \(2g\) dimensions.
* The interlacement matrix restricted to the chosen crossings
  must be singular over \(\mathbb F_2\).
* At a determinant-one point the principal minor \(L_{BB}\)
  of the [signed resolution matrix](jones-marked-determinants.md)
  must have zero determinant over the integers.

Thus a [spanning Jones-one line](jones-parallel-circles.md)
would require both odd and even nonzero rates after making the
direction primitive. The [expansion at the sign character](jones-odd-components.md)
and its [planar extension](jones-three-odd-components.md)
also exclude odd ranks \(2g-1,2g-2\) for spanning lines.
The test here only needs one smoothing at
one base point to rule out the entire line. It applies also
to any direction within an affine family, including every
nonzero binary combination of a saturated basis of directions.

The [reliability argument](jones-reliability.md) strengthens
this to the basis of **all** moving labels for closed braid
diagrams, active rank at most four, or series-parallel
active graph.

## A positive integer for a binary configuration

For a set \(O\) of distinct nonzero binary columns spanning
a \(d\)-space put
\[
            c(O)=\sum_{\substack{S\subseteq O\\
                              \langle S\rangle=\langle O\rangle}}
                                  (-2)^{|S|-d}.
\]
Then **\(c(O)\ge1\)**. In Tutte notation this is evaluation
at \((1,-1)\) of the column matroid. The following proof
uses only binary linear algebra.

The empty configuration in dimension zero has value one.
Choose a column \(e\). If it is needed for the rank, all
spanning sets include it. Project the other columns modulo
\(e\), where they stay nonzero and distinct, and use induction.
Otherwise the sets omitting \(e\) give the positive value
for deletion. The other contribution is the normalized sum
in the quotient by \(e\) on the remaining columns, with rank
target \(d-1\). There are no zero columns. Each repeated
column comes in a pair, and all contributions using a nonempty
part of this pair cancel since \(-2-2+4=0\) before common
normalization. Remove both copies of each pair. The contribution
is zero if the rank drops below \(d-1\), and positive by
induction otherwise. This proves the assertion.

## The leading coefficient

Write \(X=-t\), \(D=2-X-X^{-1}\), \(h=X-1\), and \(r=2g\).
Use the multiaffine Seifert expression \(P=D^g V\), keeping
\(D\) fixed as a Laurent polynomial in \(X\) and replacing
each independent weight by
\[
                        x_i=X^{m_i^0} y^{a_i}.
\]
If one target occurs infinitely often, this expression is
independent of \(y\). Indeed \(y=X^{2s}\) gives infinitely
many distinct roots of the difference from the target times
\(D^g\) over the Laurent field. This also justifies dividing
all the rates by their gcd, since substitution of a power
for \(y\) is injective.

Set \(y=-1\). Each state is specified by the subset \(S\)
of odd labels omitted and the subset \(R\) of the remaining
labels omitted. Its cycle space is
\(U=\operatorname{ann}(S\cup R)\). The order in \(h\) of
the state is bounded below by
\[
\begin{aligned}
 |R|+2\dim U-\operatorname{rank}(\Omega|_U)
 &\ \ge |R|+\dim U\\
 &\ \ge r-d .
\end{aligned}
\]
Indeed \(D=-h^2/X\), each omitted label in \(R\) supplies
\(1-X^{m_i^0}\), and \(\dim\langle S\cup R\rangle\le d+|R|\).
To contribute at order \(r-d\), \(S\) has to span the odd
labels. For every such \(S\) the space \(U\) is the same at
fixed \(R\). All odd factors can be taken at \(h=0\), giving
\(2^{|S|}(-1)^{|O|-|S|}\).

Compare with \(P_B\), the state expression with \(x_i=0\)
for \(i\in B\) and all remaining weights at their original
values \(X^{m_i^0}\). This already forces the omitted span
to contain \(O\), and the other odd labels become irrelevant
since their two weights sum to one. The order bound applies
again. Consequently
\[
   [h^{r-d}] P(X,-1)
     =(-1)^{|O|}(-2)^d c(O)\,[h^{r-d}]P_B.                      \tag{1}
\]
In particular the scalar in (1) is nonzero even when there
are many dependent odd-rate labels.

For a geometric reading of \(P_B\), set the weight to zero
at **one actual crossing** of each selected label. This
sets the corresponding product weight to zero. At that crossing
the normalized bracket becomes the oriented smoothing divided
by \(\delta=-A^2-A^{-2}\), while all other crossing
normalizations remain the ones for the oriented resolved
link \(K_B\). Thus
\[
                     P_B=\delta^{r-d} V_{K_B}(t).
\]
Choose either local branch of the square root around \(t=-1\).
Since \(\delta^2=-h^2/X\), the leading factor after removal
of \(h^{r-d}\) is a unit of absolute value one. The absolute
value of the coefficient on the right of (1), including its
scalar, is therefore exactly \(2^d c(O)\det K_B\). At the
left, constancy would give order at least \(r>r-d\). This
proves the theorem and explains its independence of the
chosen basis.

When the odd labels span, \(U=0\) after forcing \(B\) omitted
and \(P_B=1\). More generally if the alternating interlacement
matrix on \(B\) is nonsingular, the oriented resolution is
a knot. To see the component count attach untwisted oriented
bands at the paired points of the Gauss word on the boundary
of a disk. Its boundary follows exactly the oriented
reconnections. The band cores closed across the disk are a
basis, with mod-two intersection matrix the restricted
interlacement matrix. The radical has dimension the number
of boundary circles minus one. A knot has odd determinant,
so nonsingularity suffices. The last minor assertion follows
by using the corresponding \(E\) resolutions in the marked
determinant formula, whose phases have modulus one.

All the arguments apply after translating the line to any
integer point. For the spanning obstruction one may also
just specialize \(X=1\) at the start. In that case the
surviving signed forest sum is precisely the scalar in (1).

## Small checks

~~~sh
python3 -S scripts/jones-circle-line.py --self-test
python3 -S scripts/jones-circle-line.py 3 1 -2 1 -2 --rates 1 2
~~~

The [line checker](../scripts/jones-circle-line.py) calculates
the left side of (1) by generalized binomial coefficients.
The self-test compares to actual smoothed link brackets on
five fixed examples using two basis orders. On the figure-eight
with rates 1 and 2 the odd rank is one and (1) is \(-4\),
so even though the odd labels do not span, the line cannot
have a constant Jones polynomial.
