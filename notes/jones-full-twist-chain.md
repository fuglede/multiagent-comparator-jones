# Arbitrarily many full twists alternating with side powers

Use six ends numbered clockwise from the top left. Start with
three straight strands \(I=(16)(25)(34)\), act on the boundary,
then take the ordinary closure against \(I\). Use
\(F=(\sigma_1\sigma_2)^3\) and \(R=\sigma_3\).

**Theorem (paper proof).** In execution order apply
\[
  F^{k_0}B_0,\ R^{s_1},\ F^{k_1}B_1,\ R^{s_2},\ldots,
                  R^{s_N},\ F^{k_N}B_N .
\]
Each \(B_j\) is any positive word on \(1,2,4,5\), including
the empty word. Each \(s_i\) is an arbitrary nonzero integer.
Require
\[
         k_j\ \ge\ 1+\#\{i\in\{j,j+1\}:1\le i\le N,\ s_i=1\}.   \tag{1}
\]
If the closure is a knot, its Jones polynomial is **different
from one**. One may mirror the whole construction.
For example one positive full twist at every step suffices for
any mixture of negative side powers and positive side powers of
at least two. There is no bound on \(N\) or any word length.

The proof finds a second nonzero coefficient at most six
\(q\)-degrees from the bottom. In contrast with
[interpolation in the twist counts](jones-twist-loci.md), its
cost does not involve a product over the numbers of channels.

## Separating the two blocks

Use \(q=A^{-2},\, t=q^2,\ \delta=-q-q^{-1}\),
\(S=q^2+q^{-2}\), \(D=1+S\). Work with generators \(I+qE_i\)
and their inverses, omitting overall framing and writhe factors.
Use the [coordinates](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings)
\((a,X)\), where \(a\) multiplies the identity and \(X_{ij}\)
multiplies the matching with arcs at positions \(i,j\) of the
two rows, both read left to right. Define
\[
 G=\begin{pmatrix}\delta&1\\1&\delta\end{pmatrix},\qquad
 p=(1,-G^{-1}),\quad P(a,X)=a p,\quad Q=1-P .
\]
The three-straight input decomposes as \(p+(0,G^{-1})\).
The closing functional \(\ell\) takes the values
\[
          \ell(p)=S,\qquad
          \ell(0,X)=\delta(X_{11}+X_{22})+X_{12}+X_{21}.
\]
In the \(P,Q\) decomposition the full twist is \(P+q^6Q\).
Every \(B_j\) fixes \(p\) and preserves \(Q\); its action on
the latter has polynomial entries of nonnegative degree, by
the matching rule. In particular these words can be arbitrarily
long.

Use order at \(q=0\) as valuation \(v\), with \(v(0)=+\infty\).
For a matrix use the least entry valuation. Write
\[
      y=-q^2,\quad \beta_s=(y^s-1)/\delta,\qquad
      R^s=I+\beta_s E_3,\qquad h_s=\frac{1+S y^s}{D}.
\]
The \(P\)-to-\(P\) multiplier of \(R^s\) is \(h_s\). In fact
with \(u=(1,-\delta)^t\), the off-diagonal maps are
\[
 \begin{split}
   P R^s(0,X)&=\beta_s X_{22}p,\\
   Q R^s p&=(0,\ \beta_s S u u^t/D^2).
 \end{split}                                                     \tag{2}
\]
To see this apply \(E_3\) to the five matchings. The identity
gets a loop, \(m_{22}\) becomes the identity, \(m_{11}\)
gets a loop, and \(m_{12},m_{21}\) become \(m_{11}\).
In particular \(E_3p\) has straight coefficient
\(\delta S/D\) and only the other coefficient \(-S/D\)
on \(m_{11}\). Subtracting the \(p\) part gives (2).

The \(Q\)-to-\(Q\) map of \(R^s\) has valuation at least
\(b_s=\min(0,2s)\), since \(Q\) has integral power series at
zero and each negative crossing has valuation at least \(-2\).
Both maps in (2) have valuation at least \(b_s+1\).
The leading term and first relative correction for \(h_s\) are
\[
\begin{array}{c|c|c|c}
 s& \text{leading term} & L_s=v(h_s)-b_s &
 \text{relative coefficient at }q^2\\ \hline
 s<0&(-1)^s q^{2s}&0&-1\\
 s=1&-q^6&6&-1\\
 s=2&q^2&2&0\\
 s>2&q^2&2&-1 .
\end{array}                                                       \tag{3}
\]
All follow by multiplying numerator and denominator by \(q^2\).

## The cost of leaving the through line

Expand each \(F^{k_j}\) into its \(P\) and \(Q\) terms.
Taking all \(P\)'s gives
\[
                             H=S\prod_i h_{s_i}.
\]
Divide all contributions by \(H\). Consider a maximal consecutive
run of \(l\) choices \(Q\). The adjacent \(l+1\) edges include
both transitions, counting the input and output as edges when
necessary. On an ordinary edge subtract \(L_s\) from the order
and add one at a transition by (2). At an input or output edge
use loss zero and add one, since \(v(G^{-1})=1\) and the
functional \(\ell(0,\cdot)/S\) has valuation one. The order
from the full twists in the run is \(6\sum k_j\). Hence a lower
bound for the relative valuation is
\[
                          2+6\sum k_j-\sum L_s .                   \tag{4}
\]
For \(c\) incident edges with \(s=1\), inequality (1) gives
\(\sum k_j\ge l+c\), while \(\sum L_s\le2(l+1)+4c\).
Thus (4) is at least \(4l+2c\). Different runs have disjoint
edges and their bounds add. The all-\(P\) leading term survives,
as does its relative coefficient at \(q^2\).

By (3) that coefficient is minus the number of powers unequal
to two. If any such power occurs the proof is finished. When
\(N=0\) the only other path has order at least eight relative
to \(S\) by (4), and \(S\) has relative coefficient one at
\(q^4\). It remains to treat \(N\ge1\) and **all** \(s_i=2\).

## When the second coefficient cancels

Put \(x=q^2\). Call an index \(j\) clear if \(k_j=1\) and
neither 2 nor 4 occurs in \(B_j\). Let \(a\) count clear
interior indices and \(e\) count clear endpoints among \(0,N\).
After dividing by the leading monomial \(q^{2N-2}\), the
closure has the following successive coefficients
\[
          [x^2]=1-N+a,\qquad
          [x^3]=2-e\quad\text{if }a=N-1.                          \tag{5}
\]
Indeed the all-\(P\) part alone gives
\[
 (1+x^2)\left(\frac{1+x+x^3}{1+x+x^2}\right)^N
                       =1+(1-N)x^2+2Nx^3+O(x^4).
\]
By (4) only singleton \(Q\)'s with \(k_j=1\) remain to order
three in \(x\).

On \(Q\) the two rows act on their respective factors of the
matrix \(X\) by the two-dimensional column actions
\[
       D_1=\begin{pmatrix}-q^2&q\\0&1\end{pmatrix},\qquad
       D_2=\begin{pmatrix}1&0\\q&-q^2\end{pmatrix}
\]
for outer and inner generators. An outer generator fixes \(u\)
and the second coordinate functional. An inner one gives
\(D_2u=(1,-q^3)^t\). Subsequent positive generators keep
the first coordinate of order at least zero and the second
of order at least one. Thus the second coordinate after an inner
generator anywhere in that row has order at least one, in
place of \(-1\) for the unchanged \(u\).

For a clear interior index, (2) gives the singleton contribution
relative to \(H\) as
\[
                q^6\frac{\beta_2^2 S\delta^2}{D^2 h_2^2}
                   =x^2-2x^3+O(x^4).
\]
If an inner generator occurs in either row, the order increases
by at least one in \(x\). Endpoint singletons have order at
least three by (4), since they have only one side edge with
loss two. This proves the \(x^2\) formula. Hence we only need
the \(x^3\) coefficient when **all** interior indices are clear.

Write \(T,U\) for the products of the two row actions at an
endpoint. For \(k_j=1\) the first and last singleton contributions
relative to \(H\) are respectively
\[
 q^6\frac{\beta_2}{h_2}(T G^{-1}U^t)_{22},\qquad
 q^6\frac{\beta_2}{D^2 h_2}(Uu)^tG(Tu).
\]
Since \(G^{-1}=-qI+O(q^2)\), \(D_1(0)\) projects onto the
second coordinate and \(D_2(0)\) onto the first, the first
formula contributes \(-x^3\) at that order precisely for a
clear endpoint. In the second, the coefficient of \(q^{-3}\)
in the last pairing is \(-1\) for a clear endpoint and zero
otherwise by the estimate on \(u\). This gives the same answer.
All relative series here are even in \(q\), also seen by
the opposite parities of the two coordinates in each row.
Together this gives \(2N-2(N-1)-e=2-e\) as required.

For both coefficients in (5) to vanish every index must be
clear. Then the only surviving permutations are on \(12\)
and \(56\), since all full twists and all \(R^2\)'s are pure.
Ends 3 and 4 stay paired and form a separate component on
closure. This contradicts knothood, completing the proof.

## Checking the formulas

The [checker](../scripts/jones-full-twist-chain.py) alternates
pairs consisting of \(k_j\) and a positive word for \(B_j\)
with single signed integers \(s_i\). It returns the initial
coefficients of the crossing-phase-free bracket and tests
connectedness by endpoint permutation. For example,

~~~sh
python3 -S scripts/jones-full-twist-chain.py '[[1,[1]],2,[1,[2]]]'
python3 -S scripts/jones-full-twist-chain.py --self-test
~~~

Here the answer begins \(1+q^6\). The coefficients at degrees
two and four are zero. The self-test compares to direct matching
calculations on fixed small inputs. Only the self-test expands
the twists.
