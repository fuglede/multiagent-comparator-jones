# Arbitrary gaps between occupied indices in the parabolic problem

Use the [line group and its subset expansion](four-strand-parabolic-line.md)
for the parabolic four-braid problem. Write \(W=\prod a_{i_j}^{k_j}\)
for the indexed word before the translation \(v\) or reflection
\(\Delta\), with total exponent 1 or \(-3,-5\), respectively.
Indices in the next period are obtained by \(i\mapsto1+i\) for the
translation and \(i\mapsto1-i\) for the reflection.

**Detection theorem (paper proof).** A unit Jones knot in either row
is trivial if at most **two distinct integers** occur among the
indices of \(W\). Their distance and the length of the word are
unrestricted.

For reflection there is a further result. Allow the two central
indices 0 and 1 and both indices at any one additional level
\[
                            L=-d,\qquad R=d+1,\qquad d\ge3 .
\]
Call \(L,R\) the far positions. Read their sequence cyclically,
reflecting at the end of the period. If it changes side just once
per period, the knot is trivial. **In particular this covers the
two central indices and one arbitrarily distant index** for
\(d\ge3\). Below we also give a necessary cancellation pattern
when there are more changes. The distances 1 and 2 in this
four-index assertion are left open here.

The main calculation groups all choices at the commuting central
indices before comparing degrees. Single omitted far positions
can tie the top degree. All ties are controlled by matchings on
paths, including the signs of their leading coefficients.

## Two arbitrary indices

Recall \(y=-t,\ Z_i=y^i-1\), and
\[
 F_j=1-\frac{2-y^j-y^{-j}}{2-y-y^{-1}} .
\]
In particular \(F_0=1,\ F_1=0,\ F_{-j}=F_j\). For \(j\ge2\),
\(F_j\) has degree \(j-1\) and leading coefficient \(-1\).
In the nonempty subset sum, a selected exponent \(k\) contributes
\(Z_k\), consecutive selections contribute the \(F\) of their
difference, and the last pairing uses the next-period copy of
the first selection. Unit Jones requires the sum to vanish.
Throughout, one can negate all the powers to test degrees at
the other end, since all the pairings are reciprocal.

At distance at most two use the
[three-index theorem](four-strand-parabolic-window.md). Otherwise
combine consecutive powers at equal indices and write \(D\ge3\)
for the distance between the two remaining indices. For translation
choose the index at both ends of the word as the near index if
the ends agree, and either one if they differ. For reflection the
[two moment equations](four-strand-parabolic-line.md#lean-verification)
force one level to be zero. Indeed two distinct positive levels
would each have aggregate exponent zero, and one positive level
alone would have total exponent zero. Use the level-zero index
as near. In either case call the other index far.

Group terms by their nonempty set of selected far positions, as in
the [three-index proof](four-strand-parabolic-window.md#grouping-the-subsets-by-far-positions).
The terms without far selections sum to zero. A gap between successive
selected far positions has factor \(1+F_D^2 Z_k\) where \(k\) is
the sum of intervening near exponents. The closing factor uses
the two near sums \(i,j\) at the ends. Their simultaneous selection
gives zero since the near vertex moves by one.

* For translation the closing factor is
  \(F_D(F_{D-1} Z_i+F_{D+1} Z_j)\), labeling the ends appropriately.
  When all far positions are selected at least one of \(i,j\)
  is nonzero. Its degree is at least
  \(2D-4+\max(0,i,j)\) at a suitable end. Indeed if one is zero
  there is only one nonzero term. Otherwise the only possible leading
  cancellation needs \(i=2,\ j<0\), avoided by negating both.
  The general upper bound is \(2D-2+\max(0,i,j)\).
* For reflection the factor is
  \(F_{2D+\epsilon}+F_D F_{D+\epsilon}(Z_i+Z_j)\), with
  \(\epsilon=1\) or \(-1\) according to which way the near vertex
  reflects relative to the far one. The degree is at most
  \(2D+\epsilon-1+\max(0,i-1,j-1)\). For the complete selection the
  only possible cancellation has one exponent equal to 1 and the
  other nonpositive.
  Changing the direction avoids this unless the two are \(1,-1\).
  In that case put \(s=y+y^{-1}\), \(Y_k=y^k+y^{-k}\) and
  \(U=s-2\). The factor becomes
  \[
               \frac{2s-s(Y_D+Y_{D+\epsilon})+s^2}{U}.
  \]
  Its degree is \(\max(D,D+\epsilon)\). In all cases the loss is
  at most \(D-1\).

For either upper bound, moving intervening near powers to the ends
can raise it by at most the sum of their positive parts. A complete
selection with \(r>0\) far powers has \(r-1\) internal gaps, each
giving degree \(2D-2+\max(k,0)\), since the individual internal
near exponents are nonzero. A proper nonempty selection loses at
least \(2D-2\) in the constant part of that count. Combining powers
cannot increase the budget of positive parts and omitted far
powers cannot help. This loss beats both closing allowances,
so the complete selection survives. The one-index case follows
already from the three-index theorem.

## Two central indices and a reflected far pair

Assume \(d\ge3\). Commute and combine the central powers in each
gap of the far sequence. Merge consecutive copies of the same
far letter when the central powers between them vanish, including
across the reflected boundary. This terminates by shortening.
If there are no far letters left, cycling through the reflection
reduces everything to \(a_0^q\Delta\), the known unknot. If
there is one change of side per period this remains true after
each reduction with a nonempty far sequence. Indeed erasing
copies of a letter or a whole run cannot add a change, and the
number of changes is odd.

Select all far letters and group all choices of central positions.
Read the gaps on the extended sequence, with the index labels
reflected in the next period. In a gap write \(i,j\) for the
two central exponents. At an \(L\) endpoint index 0 is closer,
and at an \(R\) endpoint index 1 is closer. In a same-side gap
put the closer exponent first. The factors replacing a gap are
\[
\begin{aligned}
 E(i,j)&=1+H_d^2 Z_i+H_{d+1}^2 Z_j &&\text{same side},\\
 O(i,j)&=-H_{2d+1}+H_d H_{d+1}(Z_i+Z_j) &&\text{opposite sides},
 \qquad H_k=-F_k .
\end{aligned}                                                       \tag{1}
\]
Indeed central selections using both indices have a zero pairing,
and the two choices of just one index give the two products of
pairings in (1). When only a nonempty subset of far positions is
selected, merge the gaps at every skipped position by adding central
exponents coordinatewise, respecting the reflection. The very same
formulas apply. The contribution with no far selections vanishes
by combining the central powers.

### Sharp estimates for one gap

Let \(g\) be the degree of (1). For one fixed central coordinate
write \(u\) for its exponent and \(a,b\) for the costs at the two
ends of the gap. A cost is 1 if that coordinate is closer to the
far endpoint and 0 otherwise. For any gap of the complete selection
we have
\[
             g\ge d+1,\qquad g\ge d+1+u-a-b .                      \tag{2}
\]
The following table gives **all equalities in the second bound
with at least one cost 1**. In the opposite-side rows write the
coordinate being tested first.

| Type | \((u,\text{other})\) | Additional condition | Leading coefficient |
|---|---|---|---:|
| \(E\) | \((2,-2)\) | | −2 |
| \(E\) | \((2,j),\ j<-2\) | \(d=3\) | −3 |
| \(O\) | \((1,-1)\) | | −1 |
| \(O\) | \((1,j),\ j<-1\) | \(d=3\) | −2 |

For verification, in \(E\) ignore absent terms with exponent zero.
The candidate degrees are \(0,2d-2+i^+,2d+j^+\), where
\(i^+=\max(i,0)\). At least one exponent is nonzero. Cancellation
requires \(i=2,\ j<0\), since a tie of positive exponents has equal
signs. In that case use
\[
 E(2,j)=1+(1-y^{-2})(y^2 H_d^2-H_{d+1}^2)
                     +H_{d+1}^2(y^j-y^{-2}).
\]
Here \(H_{d+1}-yH_d\) has degree one and leading coefficient one
by the triangular coefficients of \(H\). Thus the middle term has
degree \(d+1\) with coefficient \(-2\). The last term has degree
\(2d-1\) with coefficient 1 for \(j=-1\), vanishes for \(j=-2\),
and has degree \(2d-2\) with coefficient \(-1\) for \(j<-2\).

For \(O\), the degree is \(2d+\max(0,i-1,j-1)\) unless one
exponent is 1 and the other nonpositive. For \(O(1,0)\) the degree
is \(2d-1\) with coefficient 1, using the first two coefficients
\(1,2\) of each \(H\). For \(O(1,-1)\) the previous formula with
\(\epsilon=1,\ D=d\) gives degree \(d+1\) and coefficient \(-1\).
For \(O(1,j)\) with \(j<-1\) add
\(H_d H_{d+1}(y^j-y^{-1})\) of degree \(2d-2\) with coefficient
\(-1\). These calculations give (2) and the table.

### Omitting far positions

Merge \(k\ge2\) successive gaps into one. Its degree is at most
the largest of
\[
                  2d,\qquad 2d+I-a-b                              \tag{3}
\]
using both coordinates in the second expression, with total
exponent \(I\) and costs \(a,b\) at the two remaining endpoints.
This follows directly from (1), even for a newly empty gap.

The original degree sum exceeds \(2d\) and for each coordinate
is at least
\[
       k(d+1)+I-a-b-2(k-1)
              =2d+I-a-b+(k-2)(d-1).
\]
Equality with the merged degree requires \(k=2\), the chosen
coordinate closer to the skipped position, and equality in (2)
on both sides for that coordinate. Also the skipped far exponent
must be negative to avoid losing the degree of its own factor
\(Z_b\). Conversely these conditions suffice. In each table row
the chosen exponent equals the sum of the endpoint costs, and the
other exponent is negative. Thus \(I=a+b+2\) and the merged
degree is \(2d+2\) with coefficient 1.

### Why cancellation needs two changes of side

Form a graph on the gaps of the complete selection. Join consecutive
gaps at an eligible skip, meaning exactly the conditions just found.
A same-side gap in an edge has leading coefficient \(-m\) with
\(m\ge2\). An opposite-side gap can be used at only one end,
since its table row singles out just one closer coordinate.
There is an odd number of opposite-side gaps by reflection, so
the nontrivial components are paths. With one far position there
are no eligible skips.

Terms of maximal degree correspond exactly to matchings of this
graph. Skipping adjacent far positions would require merging at
least three gaps. Relative to the full product, selecting an edge
between weights \(m,n\) multiplies the coefficient by \(-1/(mn)\).
This uses the merged coefficient 1 and the omitted leading
coefficient \(-1\) of the negative far power.

On a path, clearing the product of the vertex weights therefore
gives the signed matching sum with weight \(m\) at each uncovered
vertex and \(-1\) for each selected edge. From the right, start
with the empty sum value 1 and the last weight. Prepending a
weight \(m\) replaces the current value \(x\) by \(mx-x'\),
where \(x'\) is the preceding value. Since all internal weights
are at least two, these values are positive and nondecreasing
up to the last step. Zero occurs exactly when **both endpoints
have weight one and all internal weights are two**. In particular
one opposite-side gap per period can never suffice.

More explicitly, a vanishing trace sum needs a nonempty run of
far letters on one side, all with negative powers. In the central
coordinate closer to that side and then the other coordinate, the
two bordering gaps must be \((1,-1)\), and every internal gap
\((2,-2)\). These are the only table entries with the necessary
weights at the respective positions. Such a run is bounded by
two distinct changes of side modulo the period. There must also
be a run satisfying the same conditions **after all powers are
negated**. These conditions are necessary only. They prove the
one-change assertion and finish the proof.

## Lean checks

The [arithmetic module](../Proofs/FourStrandLineGaps.lean) checks
the degree comparison and the tie restriction for merged gaps,
and proves the exact vanishing criterion **path_zero** for signed
matching sums of arbitrary length via their recurrence. The
grouping, Laurent estimates and identification of the path weights
are paper arguments.
