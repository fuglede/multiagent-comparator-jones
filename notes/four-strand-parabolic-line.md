# A trace identity on the integer line for parabolic folds

This gives a group and Laurent polynomial formulation of the entire
parabolic part of the four-strand detection problem. It also proves
detection in two families of arbitrary length. The presentation and detection arguments are paper proofs. The
[moment obstructions](#lean-verification) have Lean proofs.

Use the [parabolic table and generators](four-strand-parabolic-blocks.md).
After mirroring and conjugation the fold is \(Z^e a^q\), with
\[
                  (e,q)=(0,1),(1,-3),(1,-5).
\]
Here \(a,b,c\) are the Artin generators, \(Z=(ab)^3\),
\(\Delta=bacbac,\ u=ca^{-1},\ v=bub^{-1}\).
Write
\[
                   a_i=v^i a v^{-i},\qquad i\in\mathbb Z .
\]
In particular \(a_0=a,\ a_1=c\). We will obtain a word
\[
             \beta=W S,\qquad W=a_{i_1}^{k_1}\cdots a_{i_m}^{k_m},
       \quad\sum k_j=q,\qquad
       S=\begin{cases}v&e=0,\\ \Delta&e=1.\end{cases}                \tag{1}
\]
Conjugation by \(S\) sends \(a_i\) to \(a_{\alpha(i)}\), where
\(\alpha(i)=i+1\) or \(1-i\), respectively. Thus when reading
indices cyclically use \(i_{j+m}=\alpha(i_j),\ k_{j+m}=k_j\).

**Detection results.** Assume (1) closes to a knot with normalized
Jones polynomial one. Drop all zero powers.

* If \(e=0\) and the indices belong to any three consecutive
  integers, the knot is trivial. For \(e=1\) the same holds for
  either \(\{-1,0,1\}\) or \(\{0,1,2\}\).
  The [three-index extension](four-strand-parabolic-window.md)
  proves the reflection case for any three consecutive integers.
  The [gap argument](four-strand-parabolic-gaps.md) covers any two
  integers at arbitrary distance for both tails, and additional
  reflected words with two central and two far indices.
* Suppose all cyclic jumps \(i_{j+1}-i_j\) have absolute value
  at least two. Call a position monotone when the jumps just
  before and after it have the same sign. There must be a monotone
  position with \(k_j=1\) and another with \(k_j=-1\).
  In particular a zigzag with such jumps is impossible.

The second result uses a unique leading term of a sum over subsets.
It works even for repetitions of a pattern, with no bound on
the number of different indices or the exponents at the turns.

## Exact group structure

The inverse image of \(\langle a,Z\rangle\) under folding has the
presentation of a semidirect product
\[
 \mathcal A\rtimes(\langle v\rangle\rtimes\langle\Delta\rangle),
 \qquad
 \mathcal A=\langle a_i\ (i\in\mathbb Z)\mid[a_i,a_{i+1}]=1\rangle .
                                                                    \tag{2}
\]
Both cyclic groups are infinite, \(\Delta\) inverts \(v\), and
the action on indices is as above. In particular \(\mathcal A\)
is the right-angled Artin group on the infinite path.

Indeed the [free kernel presentation](four-strand-bounded-arcs-converse.md#the-free-kernel-of-folding)
presents the inverse image of \(\langle a\rangle\) by \(u,v,a\)
with relations \([a,u]=1,\ a v a^{-1}=u^{-1}v\). Eliminate
\(u=v a v^{-1}a^{-1}\). The only relation is
\([a,v a v^{-1}]=1\). Adjoining the symbols \(a_i\) gives the
shift semidirect product, with all adjacent commutations obtained
by translating this one relation. Finally \(\Delta\) is a lift of
\(Z\) and \(\langle a\rangle\cap\langle Z\rangle=1\), giving the
second semidirect product. Its actions follow directly from the
half twist.

For a braid with the given fold we therefore start with
\(Wv^N\Delta^e\). Both \(v,\Delta\) interchange the two pairs
of punctures and every \(a_i\) preserves the pairs individually.
A four-cycle requires \(N+e\) odd. For \(e=1\), conjugating by a
power of \(v\) changes \(N\) by any even integer, so take \(N=0\).
For \(e=0\) the first derivative below forces \(N=\pm1\), and
conjugation by \(\Delta\) lets us take \(N=1\).

## One scalar for every distance

Use the standard reduced Burau matrix \(V\) of \(v\) over
\(\mathbb Q(y)\), \(y=-t\), and the
[preserved form](four-strand-burau-lattice.md) \(h\) with
\(h(e_1,e_1)=1\). Write \(z_i=V^i e_1\).
The matrix of \(a_i^k\) is
\[
                      I+(y^k-1) z_i h(z_i,-).
\]
For \(d\in\mathbb Z\) set
\[
 F_d=h(z_0,z_d)
     =1-\frac{2-y^d-y^{-d}}{2-y-y^{-1}}.                              \tag{3}
\]
To see this, \(V\) is conjugate to the matrix of \(u\) with
eigenvalues \(1,y,y^{-1}\). The pairing is a linear combination
of their \(d\)-th powers, uniquely determined by its values
at \(0,1,-1\). Those are \(1,0,0\) since \(V e_1=-y e_3\) and
the two outer lines are orthogonal. Formula (3) has these values.
In particular
\[
 F_0=1,\quad F_{\pm1}=0,\quad F_d(1)=1-d^2.
\]
For \(|d|\ge2\) it has highest degree \(|d|-1\) with coefficient
\(-1\), and the reciprocal lowest term. Indeed the subtracted
quantity is the product of \(1+y+\cdots+y^{|d|-1}\) with its
reciprocal.

Strip the scalar \(y^{2e}\) off the standard matrix. The resulting
tail matrix \(D\) is \(V^N\) if \(e=0\) and \(y^{-2}B_\Delta\)
if \(e=1,N=0\). It sends \(z_i\) to \((-1)^e z_{\alpha(i)}\),
initially using \(\alpha(i)=i+N\) for \(e=0\). Indeed
\(y^{-2}B_\Delta e_1=-V e_1\), and the half twist inverts \(v\).
Write \(T\) for the trace before stripping the scalar.
Expansion of the rank-one terms now gives
\[
 y^{-2e} T-\operatorname{tr}D
 =(-1)^e\!\!\sum_{\varnothing\ne A\subseteq\{1,\ldots,m\}}
       \prod_{j\in A}(y^{k_j}-1)\ \prod_{j\in A} F_{i_{j^+}-i_j},        \tag{4}
\]
where \(j^+\) is the next selected position, adding \(m\) at
the wrap. In particular the last pairing is with the image of
the **first** selected vector by the tail.

The required trace on the left before subtracting \(\operatorname{tr}D\)
is \(1+y+y^{-1}\) for \(e=0\) and \(-1\) for \(e=1\). Both have
zero derivative at 1, as do the tail traces \(1+y^N+y^{-N}\)
and \(-1\). Only singleton terms survive differentiation:

* For \(e=0\) we get \(0=(1-N^2)\sum k_j=1-N^2\).
  Choose \(N=1\) as above. Every singleton term now vanishes
  identically. At second order we also obtain
  \[
    \sum_{j<l} k_j k_l\,d(d-2)(d-1)(d+1)=0,\qquad d=i_l-i_j.           \tag{5}
  \]
  Indeed the two paired distances are \(d,1-d\).
* For \(e=1\) the condition is
  \[
                     \sum_j k_j i_j(i_j-1)=0.                          \tag{6}
  \]
  Thus if all powers have one sign the word uses just \(a_0,a_1\),
  and the tail interchanges them, giving a conjugate of
  \(a^q\Delta\).

After normalization the left side of (4) must be **zero**. Conversely
for a knot in (1), vanishing in (4) is equivalent to Jones one by
the trace formula and the fixed folded trace. In particular these
are equations entirely on integer data.

## A unique extreme term

Suppose all cyclic jumps have magnitude at least two, and there
is no positive single power at a monotone position. Put
\[
  p_j=\max(k_j,0),\qquad \delta_j=i_{j+1}-i_j,\qquad
                  L=\sum_{j=1}^m|\delta_j|.
\]
Call a change of sign of the jump a turn. These types are periodic
even under the reflection at the seam. There is at least one turn.
For a translation all jumps of one sign could not sum to 1,
and for a reflection all signs reverse in the next period.

Select **all turns** and exactly those monotone positions with
\(k_j>1\). The selected intervals are monotone, so none of their
pairings vanish and the highest degree of the term is
\[
 L + \sum_{\text{turns}}(p_j-1)
   + \sum_{\text{monotone }j}\max(0,p_j-1).                            \tag{7}
\]
Among selections containing every turn this optimum is unique
since no monotone \(p_j\) is 1.

Consider any other nonzero term. In an interval between two
successive selected positions suppose \(b\ge1\) turns were skipped.
Let \(P,N\) be the total positive and absolute negative variation
on that interval. Both are at least \(2\lceil b/2\rceil\) since
there are \(b+1\) sign runs. The direct jump loses
\(2\min(P,N)\) from the total variation. The degree rule
\(\deg F_d=|d|-1\) could refund 1 if the direct jump is zero.
Thus the loss is at least
\[
                  4\lceil b/2\rceil-1>b .
\]
Deleting the \(b\) turns can refund at most \(b\) in (7), and
the monotone terms there were already maximized. Summing over
the selected intervals proves strict loss. Hence (7) survives,
contrary to (4). Inverting \(y\) proves the assertion about
negative single powers, since every \(F_d\) is reciprocal.

## Arbitrary length on three consecutive indices

For the translation tail, conjugate by \(v^j\) to use the indices
\(0,1,2\). For the reflection tail the same set suffices after
possibly reflecting. The middle generator \(a_1\) commutes with
both others. Gather it in one power and combine consecutive powers
of equal indices among \(0,2\).

In moving an initial factor to the end of \(W\) by cycling (1)
one applies \(\alpha\), and in moving a last factor to the front
one applies \(\alpha^{-1}\). In particular an initial \(a_0\)
power can be moved to become \(a_1\) and collected. For translation
do the same with a final \(a_2\), for reflection with a final
\(a_0\). Repeat until the remaining alternating word \(Y\) on
\(0,2\) is empty or has the following endpoints.

| Tail | First index | Last index | Jump at the seam |
|---|---:|---:|---:|
| \(v\) | 2 | 0 | 3 |
| \(\Delta\) | 2 | 2 | −3 |

We are left with \(W=a_1^l Y\). Every term of (4) involving
this initial factor vanishes. Its next selected index, if there
is one in \(Y\), differs by one, and its singleton term vanishes
as well. The remaining terms are exactly those for \(Y\).
If \(Y\) is nonempty, its internal jumps have magnitude two.
Together with the indicated seam jump they alternate in sign,
using the sign reversal in the next period for \(\Delta\).
This also holds for a single \(a_2\) power in the reflection row.
The unique extreme term argument applies to \(Y\) itself and
contradicts vanishing.

Thus \(W=a_1^q\). In the translation case \(q=1\) and \(c v=v a\).
In the reflection case \(c^q\Delta\) is conjugate to \(a^q\Delta\).
Both [destabilize to the unknot](four-strand-parabolic-blocks.md#the-matrix-entries-of-one-block).

## Certifying nontriviality with the line group

There is a direct combinatorial test for a counterexample in
(1). This part uses the [classification of four-braid unknots](four-strand-unknot-classes.md).
A unit-Jones knot in (1) is trivial **if and only if** its indexed
word reduces to one power by the following rule. Hence finding a
reduced solution of (4) with at least two powers and a four-cycle
would suffice to disprove detection.

In \(W\), commute powers at adjacent indices and merge powers of
the same index, deleting zero powers. Also allow cycling as above,
applying \(\alpha\) to a power moved from the front to the back.
In particular, put the powers in an infinite sequence using the
twisted periodic convention. If a pair of the same index with only
commuting neighbors of that index strictly between them occurs
at two **different positions modulo \(m\)**, merge them.

This is an effective operation on the finite word. At separation less
than \(m\), cycle to include the pair in one period. At separation
between \(m\) and \(2m\), start at the first power and commute it
through the rest of the period to the end. Now cycle the prefix
preceding it. The power can merge with the indicated copy in the
next period since the intervening powers still commute with it.
For \(m\ge2\) no pair of separation at least \(2m\) is needed.
In the translation case the second translate of the first power
has index differing by two. In the reflection case, separation
\(2m\) with all intervening powers commuting would require every
other index and its reflection to be neighbors of the first.
This is impossible by parity. Separation exactly \(m\) cannot
give equal indices in either case. Stop at one power or when
there is no such merge.

For the proof use the minimum number of nonzero powers in
\(\mathcal A\), called syllable length. A word with no two equal
indices separated only by neighbors is of minimum syllable length.
Here is a short normal form argument. Consider the set of such
reduced words up to commuting adjacent commuting letters. To
append \(a_i^k\), move it left across the maximal commuting suffix
and combine with a power at \(i\) if exposed, otherwise append it.
The result is reduced. In case of deletion no new pair becomes
mergeable since a later power formerly blocked by the deleted
one would not have commuted with it. The rule is well defined
modulo commuting swaps. There is at most one exposed power at
\(i\), and a swap cannot change which powers are to its right
that do not commute with it. These operations compose by addition
at the same index, and operations at neighboring indices commute
since neither affects exposure for the other. Thus this is a
right action of (2)'s line group on the reduced classes. Acting
on the empty word with a reduced word produces its class,
whereas any word of length \(l\) produces a class of length
at most \(l\). This proves minimality.

If the procedure stops at \(m\ge2\), the line part of \(\beta^j\)
is \(W\alpha(W)\cdots\alpha^{j-1}(W)\) of syllable length \(mj\),
since even the infinite word admits no merge. This linear growth
rate is invariant under conjugation in (2). The projection acts
by index permutations, and a fixed conjugator with line length
\(b\) changes the length of the line part by at most \(2b\), by
the semidirect product rule in both directions.

Within each row (1) an unknot must be conjugate to \(c v\) for
\(e=0\) or \(a^q\Delta\) for \(e=1\). Indeed the folded integral
traces are 2 and \(-2\), respectively, with one unknot class at
each of these writhe and trace pairs. Both models have the same
fold as the input. Any conjugator folds to a centralizer element
of \(Z^e a^q\). In the projective integral group such an element
fixes the unique rational fixed line of a nonidentity shear,
so it is an upper shear. Lifting gives \(\langle a,Z\rangle\),
hence the conjugator belongs to (2). The line growth rate of
the models is at most one, a contradiction at \(m\ge2\).

At \(m=1\) translation by a power of \(v\) suffices for \(e=0\),
and (6) forces the index to be 0 or 1 for \(e=1\). This proves
the test. It also shows why the noncommuting powers left over
after reduction matter even though (4) uses only scalar pairings.

## A second moment and the short reduced words

For \(e=1\) put \(r_j=i_j(i_j-1)\). In addition to (6), one has
\[
                            \sum_j k_j r_j^2=0.                        \tag{8}
\]
To see this, set \(y=\exp z\) in (4). The pairings are even
functions of \(z\). Singleton terms at order two contribute
\(-2\sum k_j^2 r_j\), ignoring the common sign. For the pair
of indices \(i,j\) the two distances are \(j-i,1-i-j\).
Writing \(r=i(i-1),s=j(j-1)\), the product of the pairings at 1 is
\[
             (1-(j-i)^2)(1-(1-i-j)^2)=(r-s)^2-2(r+s).
\]
Thus all pairs together contribute
\[
 q\sum k_j r_j^2-\left(\sum k_j r_j\right)^2
                  -2q\sum k_j r_j+2\sum k_j^2 r_j .
\]
Cancellation, (6), and \(q\ne0\) prove (8).

**Corollary.** In both types of tail, any unit-Jones knot in
(1) with at most three powers after reduction is the unknot.
There is no bound on the indices.

Suppose the reduced length is two or three. There is no zero jump.

* If all jumps have magnitude at least two, both signs of monotone
  single powers are required. The translation has at least two
  turns, impossible with three or fewer positions. Reflection
  has at least one turn, so only three positions with one turn
  are possible. Start at the turn \(i\). Both intermediate
  indices lie strictly between \(i\) and \(1-i\), hence have
  strictly smaller \(r\). The two monotone exponents are 1 and
  \(-1\), leaving exponent \(q\) at the turn. This contradicts
  (6), since \(|q|\ge3\) and \(r\) there is positive.
* Otherwise cycle a unit jump to the beginning. Under translation
  two neighboring indices alone are covered by the three-index
  theorem. For three powers write their indices as \(i,j,l\)
  with \(|i-j|=1\). Any term containing both of the first two
  powers vanishes, and all singletons vanish. After cancelling
  \(y^{k_3}-1\), only
  \[
       (y^{k_1}-1) F_{l-i}F_{1-l+i}
               +(y^{k_2}-1) F_{l-j}F_{1-l+j}=0
  \]
  remains. Both products of pairings must vanish. Otherwise
  neither vanishes, and inverting \(y\) forces \(k_1=k_2\)
  by reciprocity. The products cannot then cancel, since each
  is strictly positive at 1. So both \(l-i,l-j\) belong to
  \(\{-1,0,1,2\}\), putting the three indices in a range of
  width two. This too gives the unknot.
* For reflection with a unit jump first, again write the first
  two indices as \(i,j\). If their \(r\) values agree, the indices
  are 0 and 1, so a merge across the seam is possible for two
  powers. With a third power (6) forces that one into \(\{0,1\}\)
  too. Otherwise the two \(r\) values are distinct. A third
  value cannot equal either, since equal \(r\) means equal
  indices or reflected indices. Commuting the first two powers
  if necessary exposes a merge inside the word or across the
  seam. Thus the \(r\) values are all distinct. Equations (6)
  and (8) exclude one or two distinct nonzero values with
  nonzero coefficients.

It remains in the reflection case to consider **three distinct
positive** \(r\) values. For this calculation label them increasingly
\(r_1<r_2<r_3\) with corresponding exponents \(b_1,b_2,b_3\).
The three moment equations give
\[
           b_i=q\,\frac{r_j r_l}{(r_i-r_j)(r_i-r_l)}
                 \qquad(\{i,j,l\}=\{1,2,3\}).
\]
This follows by applying the equations to \((X-r_j)(X-r_l)\).
Consequently \(b_1<-1,\ b_2>0,\ b_3<0\).

Put \(h_i\) equal to the distance of the corresponding index
from \(1/2\), so \(r_i=h_i^2-1/4\). At the low end, measured by
degree in \(1/y\), the singleton pairing has degree \(2h_i-1\).
For a nonvanishing pair \(i,j\), the two absolute distances are
\(h_i+h_j,|h_i-h_j|\) in some order. Thus the degree of the
pairing product is \(2\max(h_i,h_j)-2\), and the extreme pair
\(1,3\) is nonvanishing since \(h_3-h_1\ge2\). Its full term
has degree
\[
                       -b_1-b_3+2h_3-2 .
\]
This strictly exceeds the other two pair degrees and all three
singleton degrees, using \(-b_1>1\) for the third singleton.
There is no triple term because of the unit jump. Thus (4)
cannot vanish, proving the corollary.

The open algebraic problem on this part of the challenge is now
to decide vanishing of the right side of (4) on reduced words of
length at least four with a four-cycle. A solution of that equation
would certify a counterexample without a Burau faithfulness
assumption.

## Lean verification

All three modules below work in `Jones.TL₄.Line`. A signed list encodes
the index \(i\) by its sum, and a second signed list encodes the
exponent \(k\). Empty lists encode zero. The tail parameter is
`false` for \(v\) and `true` for \(\Delta\).

* [LineAction](../Proofs/FourStrandLineAction.lean) defines the
  concrete word (1) and proves the rank-one formula, its effect on
  trace, and the two tail actions over a commutative ring.
* [LineJet](../Proofs/FourStrandLineJet.lean) uses \(y=\exp(x+z)\)
  with \(x^2=z^2=0\). A three-term difference recurrence for the
  pairings gives the needed part of (3) without dividing by
  \(1-y\). The theorem `trace_jet` computes the first two
  logarithmic derivatives for arbitrary lists of powers.
* [LineObstruction](../Proofs/FourStrandLineObstruction.lean)
  proves (5) in `unitJones_translation` and (6), (8) together in
  `unitJones_reflection`. Both start with the indicated sum of
  exponents, the knot predicate, and equality of the Jones coefficient
  function to the unknot's. The reduction of general parabolic folds
  to these indexed words and the short-word corollary are outside
  the Lean statements.

## Further restriction

The [three-state expansion](four-strand-parabolic-spacing.md)
sharpens the extreme term test above. If every jump has magnitude
at least three, a solution requires nearby groups of monotone unit
powers of the same sign, for **both** signs. In particular jumps
all of magnitude at least four are impossible.
