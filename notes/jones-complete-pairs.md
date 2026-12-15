# A negative fifth coefficient for complete graphs on pairs

**Theorem (paper).** Suppose every negative crossing of a
classical knot diagram interlaces just two crossings, both
positive. On the distinct pairs that occur as these neighborhoods,
join two vertices when their members interlace. Suppose this is
a **complete graph on \(n\ge3\) pairs** and that the positive
crossings outside the pairs are mutually noninterlacing.
Then \(V\ne1\).

Write \(V(e^h)=1+\sum_{j\ge2} c_j h^j\).
In fact if \(c_2=c_3=0\) then **\(c_5<0\)**. Under the same
two equations, \(c_4>0\) through \(n=25\). At 26 pairs it
can vanish, and at 47 pairs it can vanish even without
opposite-sign equal rows. These claims allow arbitrarily large
multiplicities of the negative crossings. The outside positives
can each meet any number of pairs.

This treats graphs with \(\binom{n-1}3\) independent relations
on the triangle boundaries. Indeed the triangles at a fixed
vertex form a basis for the cycle space, by their private
opposite edges and their count. The [four-clique proof](jones-pair-degree.md)
also allows the outside positives to interlace one another
when \(n=4\). The [tree extension](jones-complete-trees.md)
allows positive chains of unbounded length at every vertex
for all \(n\).

The proof uses the symmetry of small sets of nonzero colors.
After subtracting a reference case the fifth coefficient
has negative fourth powers at the vertices and corrections
on just edges and triples. Averaging fourth powers over
independent draws of two or three vertices controls all the
corrections simultaneously.

## The formulas

Discard isolated crossings. The pairs are disjoint, and another
crossing interlaces both members of a pair or neither by
[common-neighbor parity](jones-sparse-negative.md#several-negative-classes).
Let \(S_z\) be the set of pairs seen by outside positive \(z\).
At vertex \(i\) let \(b_i\) count its negatives, let \(\chi_i\)
record whether the members of the pair interlace, and put
\[
 l_i=\#\{z:i\in S_z\},\qquad
 x_i=n-1+(l_i+\chi_i-b_i)/2,\qquad y_i=n-1-x_i .
\]
The numbers \(x_i\) are integers by even degrees.
By the [second and third invariant counts](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle),
\(c_2=c_3=0\) says exactly
\[
          \sum x_i=\binom n2,\qquad
          \sum\binom{x_i}2=\binom n3.                            \tag{1}
\]
Indeed there are no missing edges in the supports. Thus \(x\)
and \(y\) each have the same first two power sums as the list
\(0,\ldots,n-1\).

For an edge \(ij\) let \(a_{ij}\) count outside supports
containing both ends. For a triple \(\Delta\) let \(k_\Delta\)
count supports containing all three vertices. Use
\[
 Q_a=\begin{cases}0&a=0,\\ 3(a^2-1)/4&a>0,\end{cases}
 \quad b_\Delta=\sum_{ij\subset\Delta}a_{ij}-2k_\Delta,\quad
 x_\Delta=\sum_{i\in\Delta}x_i .
\]
The [binary bipartition](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle)
colors the vertices in two classes. Each \(S_z\) is monochromatic,
\(a_{ij}\) is odd within a class and zero between classes.
Consequently \(b_\Delta\) is positive odd and at least \(k_\Delta\).
A singleton support affects only \(x\).

**Coefficient identities.** Assuming (1),
\[
 \begin{split}
 c_4={}&6\binom{n+1}4
     -2\left(\sum_i x_i^3-\sum_{j=0}^{n-1}j^3\right)
     +\sum_{ij}Q_{a_{ij}}+3\sum_\Delta(b_\Delta-1),                \tag{2}\\
 c_5={}&-\sum_i x_i^3(x_i-1)-10\binom n3-12\binom n4\\
       &+\sum_{ij}(2x_i+2x_j-3n+4-a_{ij})Q_{a_{ij}}\\
       &+\sum_\Delta\left(3(b_\Delta-1)(2x_\Delta-4n+3)
                  -\tfrac94(b_\Delta^2-1)
                  +\tfrac32(k_\Delta^2-(k_\Delta\bmod2))\right).
                                                                    \tag{3}
 \end{split}
\]
All edge and triple sums are unordered. We first use the
identities, then prove them.

## Why the fifth coefficient is negative

Let \(M=(n-1)/2\) and \(s^2=(n^2-1)/12\), the mean and
variance from (1). Write \(z_+=\max(z,0)\).

The term at \(ij\) in (3) is at most
\[
  \frac19(2x_i+2x_j-3n+4)_+^3
        \ \le\ \frac{3}{32(n-3/2)}(x_i+x_j-M)^4.                \tag{4}
\]
Indeed a positive contribution is at most \(3a^2(P-a)/4\)
with \(P=2x_i+2x_j-3n+4\), maximized at \(a=2P/3\).
For \(Y=x_i+x_j-M\), use \(P=2(Y-(n-3/2))\) and
\((Y-D)_+^3\le27Y^4/(256D)\) for \(D>0\), by maximizing
the ratio at \(Y=4D\).

At a triple use \(k^2-(k\bmod2)\le b^2-1\) since \(k\le b\)
and \(b\) is odd. The contribution with \(w=b-1\ge0\)
is at most
\[
 3w(2x_\Delta-4n+5/2)-\tfrac34 w^2
       \le 3(2x_\Delta-4n+5/2)_+^2
       \le \frac{3}{4(n-1/4)^2}(x_\Delta-2M)^4.                \tag{5}
\]
The last step uses \((Y-D)_+\le Y^2/(4D)\) with
\(Y=x_\Delta-2M,\ D=n-1/4\).

Draw \(j\) independent uniform entries \(X_1,\ldots,X_j\)
of \(x\), with replacement. Let \(m_4\) be their common
fourth moment. Then
\[
 \mathbb E\left(\sum_{\nu=1}^j X_\nu-(j-1)M\right)^4
             =j m_4-(j-1)M^4+3j(j-1)s^4.                       \tag{6}
\]
Indeed expand the fourth power of \(M+\sum(X_\nu-M)\).
In addition to terms from individual draws, the only mixed
terms surviving use two squares. For \(j=2,3\) the last
two terms of (6) together are at most \(n(n-1)^2/6\) and
exactly \(n(n-1)^2/2\), respectively.

Now sum (4) and (5). The fourth powers are nonnegative, so
we may include repeated indices and divide by \(2!\) and
\(3!\), respectively. Using \(n-3/2\ge n/2\) and
\(n^2/(n-1/4)^2\le(12/11)^2\le6/5\)
bounds the total correction by
\[
 \begin{split}
 &\frac{3n}{32}\left(2m_4+\frac{n(n-1)^2}{6}\right)
   +\frac{3n}{20}\left(3m_4+\frac{n(n-1)^2}{2}\right)\\
 &\hspace{35mm}=\frac{51}{80}\sum_i x_i^4+\frac{29}{320}n^2(n-1)^2.
 \end{split}
\]
Finally \(x^3\le x^4/3+3x^2/4\) by the square of \(x(2x-3)\).
Using (1) in (3) now gives
\[
 c_5\le -\frac7{240}\sum_i x_i^4
       -n(n-1)\left(\frac{(n-2)(3n+1)}6-\frac{2n-1}8
                                     -\frac{29n(n-1)}{320}\right)<0.    \tag{7}
\]
The parenthesis is positive already at three and increases
thereafter.

## The fourth coefficient through 25 pairs

Let \(r=\sqrt{(n+1)/12}\) and put \(z_i=x_i-M\). Then
\(\sum z_i=0,\ \sum z_i^2=n(n-1)r^2\). Cauchy applied to
the other \(n-1\) entries gives \(z_i\le(n-1)r\). Summing
\[
                 (z_i+r)^2((n-1)r-z_i)\ge0
\]
gives \(\sum z_i^3\le n(n-1)(n-2)r^3\). The reference list
has zero third central moment. Hence (2) implies
\[
                c_4\ge n(n-1)(n-2)r^2(3-2r).
\]
This is positive for \(3\le n\le25\). At \(n=26\) equality
at zero requires one entry 50 and all other entries 11,
every length at most one and every \(b_\Delta=1\).
In particular singleton supports are necessary at 26.
Without them \(l_i\le\sum_{j\ne i}a_{ij}\le25\), which
cannot produce \(x_i=50\).

## Proof of the identities

### Subsets of active colors

Use the [color formula](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
with
\[
 X=-e^h,\quad q=2-X-X^{-1},\quad C=(1-X^2)/q,\quad
 H=C+X^2,\quad B=(q-1)C=1-H .
\]
First take \(q=2^m\) and colors in \(\mathbb F_2^m\). At a
vertex of nonzero color the weight is \(CX^{-2y_i-l_i}\),
and it is \(H\) at zero. For each outside label the weight
is \(X\) if the sum of its colors is nonzero and one otherwise.
There is also a sign \((-1)^{u_i\cdot u_j}\) on each edge
between the two classes, with \(u_i,u_j\) the colors.

Let \(T\) be the vertices with nonzero colors. Put
\(y_T=\sum_{i\in T}y_i\) and for each support set
\[
       D_z=|S_z\cap T|-{\bf1}_{\sum_{i\in S_z\cap T}u_i\ne0}.
\]
Define \(W_T\) as the sum over nonzero colors on \(T\) of
the signs between classes times \(\prod_z X^{-D_z}\).
The full polynomial is
\[
        V(e^h)=\sum_T C^{|T|}H^{n-|T|}e^{-2y_T h} W_T.           \tag{8}
\]
Here and below the notation with \(h\) means substitution
in the rational identities in \(X\).

For each \(T\), \(W_T\) is polynomial in \(q\) and \(X^{-1}\).
To see this expand nonzero tests by complements of zero tests.
All imposed binary equations use just one class each. On the
remaining subspaces the character sum is a nonnegative power
of \(q\) by [orthogonality](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair).
Thus (8) holds formally, and \(C=O(h)\) limits the calculation
to at most five vertices. Moreover \(q=4+h^2+O(h^4)\), so for
constant and linear terms of \(W_T\) we may use four colors.

At four colors, exchange the two coordinates on one class.
The character on a cross edge is now minus one exactly at
unequal nonzero colors. Each support's sign \((-1)^{D_z}\)
is also the product of these signs over all pairs in
\(S_z\cap T\). Indeed the nonzero indicator modulo two is
\(u_1+u_2+u_1u_2\), whose polarization is one on distinct
nonzero colors. Within each class every pair has odd coverage.
Hence the sign on \(T\) is simply
\[
               (-1)^{\#\{\text{unequal pairs of colors in }T\}}.       \tag{9}
\]
In particular the constant term depends only on \(|T|\).

### Changing the supports

Compare (8) to the same \(y\) with one support on all \(n\)
vertices. This is a formal reference calculation, with
\(a=b=k=1\) on every edge or triple as applicable. Denote
differences from this reference by \(\Delta W_T\).
There is no change on zero or one vertex, or at the required
constant order on five vertices.

On two vertices, if \(a=0\) the sum is \(-(q-1)\) by the
character. For \(a>0\) it is
\((q-1)(e^{-2ah}-(q-2)e^{-ah})\), splitting by equality.
This is also \(-(q-1)\) at \(a=1\). Consequently
\[
 \Delta W_{ij}=4Q_a(h^2-ah^3)+O(h^4).
\]
Since \(C=-h/2-h^2/2+O(h^3)\) and \(H=1+3h/2+O(h^2)\),
the changes in degrees four and five are
\[
          Q_a,\qquad (2x_i+2x_j-5n/2+3-a)Q_a.                   \tag{10}
\]

On three vertices write \(A=\sum a_e=b+2k\) on their edges.
If all vertices are in the same class, the sum is
\[
 (q-1)\left(e^{-2bh}
 +(q-2)\sum_e e^{-(b+a_e)h}
 -(q-2)e^{-Ah}
 +(-1)^{k+1}(q-2)(q-4)e^{-(A-k)h}\right).
\]
The cases are all equal, exactly one equal pair, three
distinct summing to zero, and three distinct with nonzero
sum. In the mixed case only one length \(a\) is positive.
Summing the character over the third vertex gives
\((q-1)^2e^{-2ah}+(q-1)(q-2)e^{-ah}\). Expanding either
expression gives
\[
 \Delta W_T=-24(b-1)h+
 \left(18(b^2-1)+4\sum_e Q_{a_e}
              -12(k^2-(k\bmod2))\right)h^2+O(h^3).
\]
Thus the change in degree four is \(3(b-1)\), and in
degree five it is
\[
 3(b-1)(2x_T-9n/2+9/2)
  -\tfrac94(b^2-1)-\tfrac12\sum_e Q_{a_e}
  +\tfrac32(k^2-(k\bmod2)).                                     \tag{11}
\]

On four vertices only the linear change matters. For a support
meeting \(j\) of them, sum \(-D_z\) against (9) over the
three nonzero colors at each vertex. The results are
\(0,0,48,96,96\) for \(j=0,\ldots,4\). For clarity the
individual contributions by color multiplicity are given below.


| Multiplicities | Signed count | \(j=2\) | \(j=3\) | \(j=4\) |
|---|---:|---:|---:|---:|
| 4 | 3 | −6 | −6 | −12 |
| 3, 1 | −24 | 36 | 48 | 72 |
| 2, 2 | 18 | −24 | −36 | −72 |
| 2, 1, 1 | −36 | 42 | 90 | 108 |

The sum is \(24\) times the number of triples in the four-set
meeting the support at least twice. For a triple, the number
of such supports is exactly \(b_\Delta\). Multiplying by
the leading \(h^4/16\) of \(C^4\), the net change in degree
five is therefore
\[
                  \tfrac32(n-3)\sum_\Delta(b_\Delta-1).
\]
Adding to (11) gives the triple coefficient in (3).
The edge adjustment in (11) occurs \(n-2\) times per edge,
giving the indicated edge coefficient together with (10).

### Changing the vertex lengths

We still have the single support on all vertices. First use
the list \(y_i=0,\ldots,n-1\). Give a vertex of value \(j\)
the exponent \(p=2j+1\), and define
\[
       F_p(0)=H+B X^{-p},\qquad F_p(1)=H-C X^{-p}.
\]
These are the sums of its color weight against the trivial
character or any fixed nontrivial character. The outside
weight is \(X+(1-X){\bf1}_{\sum u_i=0}\). Averaging all
characters to test this zero sum gives the reference value
\[
 \left(X+\frac{1-X}q\right)\prod_{j=0}^{n-1}F_{2j+1}(0)
 +\frac{(q-1)(1-X)}q\prod_{j=0}^{n-1}F_{2j+1}(1).                \tag{12}
\]
Its coefficients of degrees four and five are
\[
       6\binom{n+1}4,\qquad
       -18\binom n3-42\binom n4-24\binom n5.
\]
Here is a short way to check the expansion. In \(\log F_{2j+1}\)
the coefficient of \(h^k\) has degree at most \(k-1\) in
\(j\) for \(k\ge1\), since \(B,C\) vanish at zero. Summing
over \(j\) gives degree at most \(k\) in \(n\), and
exponentiating preserves that bound. Substitution in (12)
for \(n=0,\ldots,5\) gives the rows
\((0,0,0,6,30,90)\) and \((0,0,0,-18,-114,-414)\),
determining both polynomials.

Now let \(Y_k\) denote the difference of the \(k\)-th power
sum of \(y\) from this list, and \(X_k\) the corresponding
difference for \(x\). The first two differences vanish.
In (8) the sums on each subset size have symmetric weights,
so through degree five the change comes only from sizes
one and two. Indeed at size \(j\ge3\) we use powers of
\(y_T\) only through degree two, whose sums agree by (1).

At size one, expand \(BH^{n-1}\sum_i e^{-2y_i h}\).
The changes are \(2Y_3\) and \(-Y_4+(3n-1)Y_3\).
At size two the leading weight per pair is \(-3h^2/4\)
by (9). The only change is \((n-4)Y_3\) at degree five
since
\(\sum_{i<j}(y_i+y_j)^3=(n-4)\sum y_i^3+3\sum y_i\sum y_i^2\).
Consequently the net changes are
\[
           2Y_3=-2X_3,\qquad
          -Y_4+(4n-5)Y_3=-X_4+X_3.
\]
Combining these with (12) proves (2) and (3), using
\(\sum_{j=0}^{n-1}(j^4-j^3)=8\binom n3+30\binom n4+24\binom n5\).

## Examples with vanishing fourth coefficient

Start with two copies of the list of vertices in the same
order and a chord enclosing just the first copy. This is the
one full support. Add an even number of nested chords around
any of several disjoint intervals of the first copy, each a
singleton or a pair. Replace each vertex by two nonadjacent
twins with \(b_i\) negatives at its first visit, as in the
[complete graph examples](jones-pair-degree.md#complete-graphs-and-checks).
Choose \(b_i=2(n-1-x_i)+l_i\). All lengths below are
positive odd. The word is classical by the same plane test.
In fact the additional chords come in identical pairs, so
their effect on degrees and common-neighbor counts is even,
and they can use the checkerboard bit of the full support.

* At \(n=26\) take \(x=(50,11,\ldots,11)\) and add 50
  singleton chords at the first vertex. Here \(b_1=1\)
  and all other \(b_i=29\). The first nonzero coefficient
  of \(V(e^h)-1\) is \(c_5=-6\,663\,150\).
* At \(n=47\) take \(x=(115,21,\ldots,21)\). Add 618 chords
  enclosing vertices 1 and 2, and 90 enclosing vertices 3
  and 4. The negative lengths are \(481,669,141,141\)
  followed by 43 copies of 51. Every outside support has
  size at least two, so no opposite-sign equal rows occur.
  Formula (2) vanishes because
  \(309(309+91)+45(45+91)=129720\). The first nonzero
  coefficient is \(c_5=-353\,720\,640\).

Both can be checked directly without expanding a large state
sum. In (12) absorb singleton chords into \(p_i=b_i-\#\{\text{singletons at }i\}\).
For \(a\) extra chords on \(i,j\), replace the two factors
at character type \(s\) by
\[
       X^a F_{p_i}(s)F_{p_j}(s)
       +(1-X^a)\left(H^2+(q-1)C^2 X^{-p_i-p_j}\right).
\]
Indeed the second term enforces equal colors, so the two
characters cancel. The [checks](../scripts/jones-complete-pairs.py)
use this product, the reference interpolation, and full
binary state sums on small classical examples. The
[Lean module](../Proofs/JonesCompletePairs.lean) checks
the inequalities and moment arithmetic. The color formulas
and diagram arguments are paper proofs.

~~~sh
python3 -S scripts/jones-complete-pairs.py
lean Proofs/JonesCompletePairs.lean
~~~
