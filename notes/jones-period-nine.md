# Jones detection at chord period nine

**Theorem (paper).** Under the
[exceptional atom hypotheses](jones-nested-pentagons.md), period
nine forces \(c_5-6c_4<0\) on the connected interlacement summand.
Consequently in the sign class where each negative crossing
interlaces just two crossings, both positive, a counterexample
with independent triangles on the neighborhood pairs requires
**period seven or eight**.

The difficulty specific to nine is that different pentagon
patterns can use the same square. We count the uses separately
for two kinds of square and prove a bound for the extra terms
using the order of the chord ends.

## The two kinds of square

Use \(Q,t,q,s_j\) for the exceptional atom, triangle count,
diamond count and induced cycle counts. Use the
[levels modulo nine](jones-chord-period.md) and the angular
intervals about \(P\) of the period theorem. By
[plane parity](jones-cycle-edge.md#which-cycles-need-to-be-counted)
all induced pentagons enclose \(P\). Their successive level gaps
are \(1,2,2,2,2\) up to rotation. There are at most nine patterns,
one per possible starting level of the unit edge. Write \(p\)
for the number of patterns that occur.

Every induced square is zero modulo triangles since four steps
have total length at most eight. We will use the
[five-vertex score](jones-wheel-blocks.md#a-more-general-test-with-counts)
in the form
\[
           R_{60}\le 30s_5-36s_4-96W-60D,                        \tag{1}
\]
where \(W\) counts induced four-spoke wheels and \(D\) induced
copies of \(K_{2,3}\). This follows from
[the square estimate](jones-chord-heights.md#paying-for-the-squares),
keeping the unused \(K_{2,3}\) terms as well.

Fix a pattern and apply the [nesting lemma](jones-nested-pentagons.md#a-nesting-lemma).
There are two consecutive fixed chords \(u,v\). Write the pentagons
\(u,v,a,b,c\). Let \(b_0\) have largest interval at its position.
Every choice of \(a,b,c\) also gives the choice \(a,b_0,c\).

* For each pentagon with \(b\ne b_0\), assign 30 to the square
  \(a,b,c,b_0\). These assignments are distinct for this pattern.
* With \(b=b_0\), let \(i,j\) be the numbers of choices at the
  other two positions. They give \(\binom i2\) and \(\binom j2\)
  squares, by pairing choices as in the
  [period ten count](jones-nested-pentagons.md#counting-by-the-middle-vertex).
  Allow 30 once for the pattern and use
  \[
               30(ij-1)\le36\binom i2+54\binom j2.                \tag{2}
  \]
  Indeed with \(d=i-j\) the difference is
  \(18d^2+6d(j-3)+15(j-1)(j-2)\).
  This is nonnegative for integral \(d\) at \(j=1,2\).
  At \(j\ge3\) twice the expression is
  \((6d+j-3)^2+29(j-3)^2+90(j-3)+60\).

Each square used has two opposite vertices at the same level,
and the other two at levels separated by three or four, taking
the shorter cyclic distance. These are induced squares since
the two possible diagonals are excluded by their levels.
Call the latter distance the span of the square. A span of
three means the repeated level is incident to the pattern's
unit step. The two positions of \(a,c\) are nonconsecutive,
so at most one is of this kind. In (2) put that one first.
Thus a square of span three is assigned at most 36 within a
pattern, and one of span four at most 54. Distinct repeated
positions give distinct squares.

For span three the complementary three steps must all have
length two. There is only one possible pattern. For span four
the three steps have lengths \(1,2,2\) in some order, giving
at most three patterns. Write \(S\) for the number of distinct
span-four squares assigned any amount. Using 36 once per
square from (1), we obtain
\[
                 30s_5\le 30p+36s_4+126S ,                       \tag{3}
\]
since \(3\cdot54-36=126\).

## The common neighbors of a repeated pair

Fix the two same-level vertices \(x,y\) of a square counted in
\(S\). They are alternatives in a single position of some
pattern. By nesting we may assume that the angular interval
of \(x\) is strictly inside that of \(y\). Take their level to
be zero. Separate their common neighbors into sets \(L,M,N,R\)
at levels \(-2,-1,1,2\), respectively. These are all the
possibilities, and the only possible edges between the common
neighbors are of types \(LM,MN,NR\). Put \(l=|L|,\ r=|R|\).
The square supplies a member of each of \(L,R\), and there
are at most \(lr\) such squares for the pair.

We claim that \(M,N\) are nonempty, and that there is an edge
between them.

First take \(a\in L,\ c\in R\) from a span-four square. It is
a square with no hub, since a hub would be at level zero to see
both \(a,c\), yet would have to see \(x,y\). In angular directions
it is the union of two paths \(a\to x\to c,\ a\to y\to c\) of
length-two edges. The cyclic triangle directions reverse all
four edges. Thus in either cyclic order of the square one of the
two paths gives both forward edges. The
[square argument](jones-chord-heights.md#paying-for-the-squares)
gives a third chord on each of these edges seeing three rim
vertices. On the first edge it is at level \(-1\), so cannot see
\(c\). It therefore sees both \(x,y\) and belongs to \(M\),
adjacent to \(a\). On the second edge it is in \(N\) and adjacent
to \(c\).

The neighborhood of \(x\) in \(Q\) is connected. Otherwise split
\(x\) into copies, one per neighborhood component, assigning edges
accordingly. All triangles survive and remain independent. The
graph stays connected since \(Q-x\) is connected, and the cycle
rank decreases by at least one. Thus all cycles of the split graph
are spanned by triangles. But a pentagon using \(y\) in place of
\(x\) avoids \(x\) altogether and survives the split. Projecting
a filling by triangles back to \(Q\) contradicts its nonzero
winding.

The neighbors of \(x\), like its common neighbors with \(y\),
can only have levels \(-2,-1,1,2\). Hence some neighbor \(m'\)
at level \(-1\) crosses a neighbor \(n'\) at level 1. We need
both to see \(y\) as well. Write \(s_z,e_z\) for the start and
end of an interval, using a lift of the interval of \(y\)
containing that of \(x\). For all neighbors at level \(-1\)
the end lies inside the interval of \(x\), and for all neighbors
at level 1 the start lies inside it. In this lift
\[
                            e_{m'}>s_{n'} ,
\]
since the three intervals of the triangle \(m',x,n'\) meet.

If \(m'\) does not see \(y\), it starts inside the interval of
\(y\), before \(s_x\). Each \(m\in M\) starts before \(s_y\).
As \(m,m'\) are at the same level their intervals cannot have
alternating ends. Both contain \(s_x\), so \(e_m>e_{m'}\).
Thus the latest end among neighbors of \(x\) at level \(-1\)
is attained in \(M\). Symmetrically the earliest start at
level 1 is attained in \(N\). Choose these two common neighbors
\(m,n\). We have \(e_m>s_n\), and they alternate since \(m\)
starts before \(s_x\) and \(n\) ends after \(e_x\). This proves
the claim.

## Paying for the repetitions

Use the terms \(96W+60D\) in (1). For each repeated pair
\(x,y\) as above, fix the edge \(mn\) just proved to exist.
We exhibit at least \(126lr\) in these terms.

First take triples of common neighbors of the four types
\(LLR,LRR,LLn,mRR\), where a repeated letter means two distinct
elements of that set. They are independent triples and thus give
induced \(K_{2,3}\)'s with centers \(x,y\). Their total is
\[
           30\big(lr(l+r-2)+l(l-1)+r(r-1)\big).                   \tag{4}
\]
Next for each \(a\in L\) use the following rule.

* If \(a\) sees \(m\), take the wheel with hub \(m\) and rim
  \(x,a,y,n\). This supplies 96.
* Otherwise take the independent triple \(a,m,c_0\) for any
  fixed \(c_0\in R\), supplying 60.

For each \(c\in R\) use the reflected rule, with wheel of hub
\(n\) and rim \(x,m,y,c\) if \(c\) sees \(n\), and otherwise
the triple \(a_0,n,c\) with \(a_0\in L\) fixed. These triples
are distinct from one another and from those of (4). Nor can
any contribution be used for a different pair. Each \(K_{2,3}\)
determines its two centers and each wheel used here determines
\(x,y\) as the unique same-level opposite pair of its rim.

Adding just \(60(l+r)\) to (4) and subtracting \(126lr\) gives,
with \(u=l-1,\ v=r-1\),
\[
 -6-6(u+v)+27(u^2+v^2)+33(u-v)^2+30uv(u+v).
\]
This is nonnegative unless \(l=r=1\), where six more suffice.
A single wheel in the second count gives 36 more. If neither
wheel occurs, the sole member of \(L\) misses \(m\) but has
another neighbor in \(M\) by the square argument above.
Together these two members of \(M\) and the member of \(R\)
give one further independent triple. This proves
\[
                            96W+60D\ge126S .                     \tag{5}
\]

By (1), (3) and (5), \(R_{60}\le30p\). We have \(t\ge p\)
because each pattern includes a length-two edge immediately
after its unit step. These edges have distinct starting levels,
and each triangle contains only one length-two edge.
Also \(2q\ge t+4\). Every triangle participates in at least
one diamond by the
[no separator argument](jones-nested-pentagons.md#finishing-the-estimate),
and each of the four triangles on one wheel participates in at
least two. Consequently
\[
          48+6t+30q\ge108+21t\ge108+21p>30p ,
\]
using \(p\le9\). The
[upper rank estimate](jones-clique-separators.md#where-the-short-cycles-contribute)
finishes the proof.

## A square used three times

Use the following base word.

~~~text
0 10 7 8 10 11 1 9 11 12 2 0 12 13 3 1 13
14 4 2 14 15 9 3 15 16 5 6 4 16 7 5 8 6
~~~

Apply the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on 0 through 9 with internal bits zero and negative multiplicities
\[
                     (7,6,6,6,8,3,5,5,3,6).
\]
The remaining letters are positive. Take the checkerboard bits
on pairs to be \(0,1,0,1,0,0,0,1,1,1\) and on each negative
or outside letter the opposite of the bit of the pairs it sees.

The 82-crossing diagram has one atom with \(t=10,\rho=11\)
and period nine. It has six induced pentagons, obtained by
using either 2 or 9 on the path from 0 to 4, then returning
along \(4,6,7,0\), \(4,5,7,0\) or \(4,6,8,0\).
Thus the square \(0,2,4,9\) occurs in all three possible patterns.
The common neighbors of 2 and 9 form the path \(0,1,3,4\)
giving two wheels. The coefficient formulas give
\[
                     V(e^h)=1+180h^4-84h^5+O(h^6).
\]

The [checker](../scripts/jones-period-nine.py) verifies the pattern
multiplicities and the example, including the two wheels as distinct
five-sets. [Lean](../Proofs/JonesPeriodNine.lean) checks (2), the
numerical bounds for a repeated pair and the final implication.
The geometric and diagram arguments are paper proofs.

~~~sh
python3 -S scripts/jones-period-nine.py
lean Proofs/JonesPeriodNine.lean
~~~
