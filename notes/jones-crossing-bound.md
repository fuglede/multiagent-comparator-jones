# Crossing number from the Jones polynomial at minus one

The [working paper](../output/pdf/jones-arborescent.pdf) gives a
standalone proof in Sections 2 through 5 and examples with linear
growth among prime knots in Section 8.

**Theorem (paper proof).** For every arborescent knot \(K\) of
determinant one,
\[
 \boxed{\quad c(K)\ \le\ \frac{5}{24}\,\kappa(K),\qquad
 \kappa(K)=[\theta^2]\,|V_K(-e^{-i\theta})|^2 .\quad}
\]
Equality holds exactly for connected sums of copies of \(T(3,5)\)
and its mirror, including the empty sum. In particular **only finitely
many determinant-one arborescent knots have bounded \(\kappa\)**.
A fixed Jones polynomial of determinant one therefore occurs on only
finitely many arborescent knots. In fact only its first three Taylor
coefficients at \(-1\) are needed for finiteness.

This strengthens [arborescent detection](jones-arborescent-curvature.md).
We use the bracket formulas (1), (3) and the cyclic triple estimate
there. There are two issues with just iterating the lower bound of 288
from that note. A rational cap can collapse a long part of a tree,
and keeping the tree size bounded still allows arbitrarily complicated
edge maps. We retain every vertex when we cap. A sum over paths then
controls the lengths of short representatives for the original maps.

## A tree with three slots at every vertex

Regard a rationally closed sum expression as an unrooted tree. A sum
together with its outside tangle is a cyclic numerator closure of three
boxes. These are the three slots of its vertex. An internal edge carries
the boundary operations between two vertices. A leaf is a rational
tangle, with the operations on that edge already absorbed. At any vertex
one may take any of the three slots as the outside by cycling the boxes.
One keeps their cyclic order. Reversing the view of a box can require a
half turn, which costs no crossings.

At a vertex an integral leaf can be absorbed as twists, removing that
vertex. An infinity leaf splits the closure into the connected sum of
the denominator closures in the two remaining slots. Each summand is
again rationally closed, and has determinant one by multiplicativity.
With no vertex the knot is rational of determinant one, hence trivial.
These operations terminate. Since crossing number is subadditive and
\(\kappa\) additive here, it suffices to treat a tree with at least
one vertex in which **every leaf denominator is at least two**.
We call the vertices of this tree simply vertices, excluding the leaves.

Use the [bracket column at zero](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one).
At a vertex \(v\), write \(u_i=(q_i,p_i)^t\) for the column coming
into slot \(i\) from its branch, \(q_i\ge0\), up to overall sign.
The determinant-one hypothesis gives
\[
           p_1q_2q_3+q_1p_2q_3+q_1q_2p_3=\epsilon,\qquad
           \epsilon=\pm1.                                      \tag{1}
\]
Thus all columns are primitive, the \(q_i\) are pairwise coprime,
and a zero denominator forces the other two to equal one.
The column going out towards slot \(i\) is the sum column of the
other two branches,
\[
       w_i=(q_jq_k,p_jq_k+q_jp_k)^t,\qquad \{i,j,k\}=\{1,2,3\}.
\]
In particular \(P_0(u_i,w_i)=\epsilon\) for
\(P_0((a,b),(c,d))=ad+bc\).

## The path formula

Put \(h_i=q_i^2\), and set
\[
 B_{v,i}=\frac{(h_j-1)(h_k-1)}2,\qquad m=(f+1)/2.
\]
Here \(f\) is the [boundary invariant](jones-arborescent-curvature.md#a-boundary-invariant-and-its-sign)
of the respective branch. Write \(m_i\) for the incoming value.
Rational leaves have value zero, boundary operations preserve it,
and formula (1) of that note gives the outgoing value
\[
                    B_{v,i}+h_jm_k+h_km_j .                    \tag{2}
\]
By (1) every \(B_{v,i}\) is zero or at least 12. It is positive
exactly when \(q_j,q_k\ge2\). Every value entering across an internal
edge is at least 12. Indeed two leaves give this directly. With one
leaf the other branch has coefficient at least four. With two internal
branches at least one coefficient is nonzero. This proves the assertion
by induction from the ends.

Let \(\kappa_v\) be the curvature of the cyclic triple obtained by
replacing all three inputs at \(v\) by rational tangles of columns
\(u_i\). It has determinant one. It is zero if any \(q_i\le1\),
by absorption or splitting. Otherwise the cyclic triple estimate
applies.

For an unordered pair of distinct vertices \(x,y\), take the path
\(P\) between them. At each end use the slot pointing along the
path, and denote the corresponding numbers by \(B_x(P),B_y(P)\).
At an interior vertex \(v\) use the unique slot **off** the path
and denote its square denominator by \(h_v(P)\). Then
\[
 \begin{split}
 C(P)&=2 B_x(P)B_y(P)\prod_{v\in P^\circ} h_v(P),\\
 C_*&=\sum_P C(P),\qquad
 \boxed{\displaystyle \kappa(K)=\sum_v \kappa_v+C_*.}          \tag{3}
 \end{split}
\]

To prove this, cut one internal edge, replacing the opposite branch
on each side by a rational tangle of the same column at zero.
These are exactly the fillings of the
[cut identity](jones-arborescent-curvature.md#the-cut-identity).
In the normalized bases the columns are the two basis vectors, and
undoing the boundary moves gives the stated slopes. All remaining
columns at zero are unchanged, so the two smaller trees retain their
local data. We allow all rational leaf slopes in proving (3).
The correction in the cut identity is twice the product of the
incoming \(m\)'s. Expanding both by (2) gives exactly the paths
crossing the cut, once each. Induction supplies paths entirely on
either side and the vertex terms. This also proves
\[
              \sum_{(v,i)\ {\rm internal}} B_{v,i} m_i=C_*,
      \qquad  \sum_{(v,i)\ {\rm internal}} B_{v,i}\le C_*/12 .  \tag{4}
\]
Indeed each path appears once from each end in the first sum,
with half its weight each time. The inequality uses the original
reduced tree.

## Drawing the same knot with short boundary words

At each vertex we may change \(p_i\) to \(p_i+n_iq_i\) for any
integers with \(\sum_i n_i=0\). Insert cancelling twists on the
arcs between two adjacent boxes, absorbing one twist into each.
The twist can sit at either end of a box. Moving one across the
box by a flype flips the contents, as in
[Kauffman and Lambropoulou, the discussion of flypes](https://homepages.math.uic.edu/~kauffman/RTang.pdf).
Keep the flip when the box is nonrational. Equivalently one can keep
the twists at the ends where they were inserted. The two end choices
have the same action on columns. The operations take place in the
three collars at this vertex and leave the other vertex charts alone.
In particular they do not have to commute through a subtree.

Make the following choices, writing \(w_i=(c_i,d_i)^t\).

* With all \(q_i\ge2\), first take positive residues less than \(q_i\).
  The sum of fractions is \(N+\epsilon/(q_1q_2q_3)\) with
  \(N\in\{1,2\}\). Subtract one at \(N\) slots. This gives
  \(|p_i|<q_i\) at each slot.
* With exactly two \(q_i\ge2\), take the integral numerator zero,
  the first remaining numerator strictly between zero and its
  denominator and the second strictly between minus its denominator
  and zero. Equation (1) gives the latter interval.
* With exactly one \(q_i\ge2\), take the integral numerators zero
  and the remaining numerator \(\epsilon\). With all \(q_i=1\)
  take just one numerator \(\epsilon\).
* With one zero denominator take the two integral numerators zero.
  The twist at infinity can balance their shifts.

In all cases
\[
  \max(|q_i|,|p_i|,|c_i|,|d_i|)
                \le M_{v,i}=\max(q_i,q_jq_k).
\]
For \(q_i\ge2\) use \(q_i d_i+p_i c_i=\epsilon\) and \(c_i\ge1\)
to see \(|d_i|\le c_i\). For the other slots this follows directly.

We claim the following diagram bound, with each internal edge counted
at both ends:
\[
      c(K)\le\sum_{\rm leaf\ slots}q_i+
                   \sum_{\rm internal\ slots} M_{v,i}.         \tag{5}
\]
For a leaf \(|p_i|<q_i\). The subtractive Euclidean algorithm gives
a rational diagram with at most \(q_i\) crossings, reflecting signs
if necessary.

For an internal edge, express its gluing from the second vertex
chart to the first by a projective unimodular matrix \(g\) of
determinant one. In the convention of cyclic numerator gluing,
\[
 u=g w',\qquad u'=g^* w,\qquad
 g^*=L_0g^t L_0=Dg^{-1}D,\quad
 L_0=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 D=\operatorname{diag}(1,-1)
\]
up to signs. Indeed an empty edge gives the numerator pairing
\(P_0\), and transferring a word to the other side takes the
adjoint for that pairing. This also follows by testing every pair
of rational inputs. In particular \(g\) takes the two columns
\((w',Du')\) to \((u,Dw)\) up to individual signs. Both matrices of
columns have determinant \(\pm1\) by (1). Choose signs giving
determinant one at both ends. The map between the resulting bases
is \(g\) projectively since the two possible simultaneous sign
choices agree projectively.

Here are two details ensuring that shortening these matrices is a
diagram argument.

1. An integral determinant-one matrix with largest absolute entry
   \(M\) needs at most \(M\) elementary shears by one, allowing
   quarter turns for free. When no entry is zero, the two products
   in the determinant have the same sign. After taking absolute
   values the columns are comparable coordinatewise, since strict
   opposite inequalities would give absolute determinant greater
   than one. Subtract the smaller from the larger with signs chosen
   to cancel. The absolute maximum drops unless it was tied in a
   row, which can occur only for a tie at one by unimodularity.
   A zero entry leaves a triangular shear up to quarter turns and
   overall sign, and the all-unit case without a zero has even
   determinant. This proves the bound. Both shears are single
   crossings up to quarter turns, using the twist and its conjugate.
2. The action on slopes of the four-pointed sphere has kernel the
   Klein four group, realized by the half turns of the box
   (Farb and Margalit, *A Primer on Mapping Class Groups*, §2.2.5,
   [also these notes, §3](https://web.math.ucsb.edu/~shokrian/Mapping_Class_Group_Notes.pdf#page=7)).
   The slope action here is the usual one, in denominator-first
   coordinates, as seen on rational tangles. Use the actual residual
   half turn in each shortened word. Turning the whole diagram of a
   box in space adds no crossings, including for a horizontal or
   vertical flip. Discarding that operation could change the knot.

Apply the matrix bound to the two bases separately, inverting one
word. This costs at most \(M_{v,i}+M_{v',i'}\) for the edge.
Root the tree anywhere and apply the words to child diagrams before
joining them. This proves (5).

## Paying for the crossings

Classify a vertex by the number of its denominators that are at
least two. Let \(A_v\) be its contribution to (5).

**Three large denominators.** Write \(Q=q_1q_2q_3\). We have
\[
 A_v\le\sum_i q_i+\sum_{i\ {\rm internal}} q_jq_k,\qquad
 \sum_i q_i\le \frac5{24}\kappa_v .                           \tag{6}
\]
For the second inequality, \((2,3,5)\) and \((2,3,7)\) give
\(10,12\) on the left and \(10,45\) on the right. In every
other case \(Q\ge60\) and \(\sum_i q_i/Q\le1/4\). Indeed the
sorted triples are bounded below componentwise by \((3,4,5)\),
\((2,5,7)\) or \((2,3,11)\). Now use
\(\kappa_v>Q^2/50\) from the
[cyclic triple estimate](jones-arborescent-curvature.md#the-cyclic-triple).
Thus (6) is strict in its second inequality except at \((2,3,5)\).

For any two large denominators the corresponding
\(B_{v,i}\ge (q_jq_k)^2/3\ge 2q_jq_k\), since the smaller is at
least two and the larger at least three. In particular every
internal cost in the second sum in (6) is at most \(B_{v,i}/2\).

**Two large denominators.** Write them as \(q,r\).
The unit slot \(i\) is internal. Then
\[
          A_v\le qr+2\max(q,r)\le 2qr\le B_{v,i}.
\]

**No large denominator.** Here \(A_v\le3\), and all three slots
are internal. In a tree with at least two vertices the number of
degree-three vertices in the internal tree is the number of its
ends minus two. Each end has two rational leaves, hence two or
three large denominators, and contributes at least 12 to the sum
of internal \(B_{v,i}\)'s. So all vertices with no large denominator
together cost at most one quarter of that sum. For a single vertex
this case cannot occur.

**One large denominator.** Write it as \(q\). The other two slots
are internal. Consider paths going through these two slots, so the
factor at this vertex in (3) is \(q^2\). Call each such occurrence
a mark on the path. On a given path with marks of weights
\(h_1,\ldots,h_s\), give mark \(a\) the amount
\[
                        C(P)\bigg/\prod_{b\ne a} h_b .
\]
The total given out is at most \(C(P)\), since each \(h_b\ge4\)
and \(s/4^{s-1}\le1\) for \(s\ge1\). Each one-large vertex occurs
as a mark on at least one path of positive weight. To see this,
expand the two incoming values from its unit slots by (2). Both
are at least 12, so take a positive term from each and concatenate.
The two endpoint factors are at least 12 each and all remaining
nonzero factors are positive integers. Even after dividing out
all other marks, this gives at least \(288q^2\) at the vertex.
Consequently
\[
    \sum_{\text{one large}} A_v
       \le \sum_{\text{one large}}3q
       \le \tfrac32\sum_{\text{one large}}q^2\le C_*/192 .
\]

Combining these estimates and (4) gives
\[
 c(K)\le \frac5{24}\sum_v\kappa_v
        +\frac54\sum_{(v,i)\ {\rm internal}} B_{v,i}
        +\frac{C_*}{192}
 \le \frac5{24}\sum_v\kappa_v+\frac7{64}C_*
 \le \frac5{24}\kappa(K).
\]
Every internal edge has positive cut correction and hence \(C_*>0\)
when the tree has more than one vertex. The last inequality is
then strict.

## Equality and finiteness

A single vertex can attain equality only for the triple \((2,3,5)\).
For a fixed sign in (1), reducing modulo each denominator fixes
the numerator modulo that denominator. Thus the slopes differ
from \((-1/2,1/3,1/5)\) or their negatives by integer shifts of
sum zero and a permutation. Permutations of a triple are realized
by cycling and reversing the boxes, since rational tangles are
invariant under flips. The result is
[\(P(-2,3,5)=T(3,5)\) up to mirror](https://msp.org/agt/2005/5-1/agt-v5-n1-p01-p.pdf#page=20),
of crossing number ten.

Returning to the initial connected sums, strictness in any factor
would imply strictness for the sum. Conversely crossing number is
additive on sums of torus knots, including mirrors, by
[Diao, *The additivity of crossing numbers*](https://doi.org/10.1142/S0218216504003524).
Thus every indicated sum attains equality. Finally a bounded crossing
number permits only finitely many diagrams without redundant components,
up to planar isotopy. This gives the asserted finiteness.

The [exact examples](../scripts/jones-crossing-bound.py) compare
the path expansion with raw brackets and reconstruct edge words.
They are regression checks. The tree argument and isotopies above
are paper proofs.
