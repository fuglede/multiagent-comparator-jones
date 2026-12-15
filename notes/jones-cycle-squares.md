# Arbitrary signed twists around a cycle of squares

Use a knot diagram with all remaining totals even after
[erasures](jones-seifert-flow.md#simplifying-the-actual-knot).
Suppose one interlacement component is a
[cycle with a square on each edge](jones-square-detours.md).
The base cycle has even length \(r\ge4\). At vertex \(i\)
write \(n_i,p_i,q_i\) for the signed half-lengths at the
vertex itself and at its private copies on the previous and
next edges, respectively. All \(3r\) numbers may be varied
independently through nonzero integers.

**Theorem (paper).** If the Jones polynomial is one, then
at some vertex \(p_i\ne q_i\) and the three half-lengths,
up to permutation and simultaneous negation, have the form
\[
                        (a,-a,-b),\qquad 0<a\le b .             \tag{1}
\]
In other words, the magnitude of the lone sign must tie the
smaller magnitude of the other sign. In particular there is
**detection whenever the two private lengths agree at each
vertex**, with no restrictions on signs or sizes. This includes
mixtures of triples \((n,-2n,-2n)\), where the local matrices
in the earlier determinant bound are singular, with triples
\((n,-n,-n)\), where the fourth moment can vanish.

There is also a **one-sided** test below. It allows ties of
one orientation and sometimes detects a knot even when an
entire end of the Jones polynomial begins like the unknot.
We give an exact two-by-two matrix formula with no length
restrictions.
The [path expansion](jones-cycle-arcs.md) gives a separate
test for the remaining cases. Jones one requires at least
three vertices where a private length differs from the
negative of the central length.
The [derivative at the fourth root of unity](jones-at-i.md#squares-on-a-cactus)
excludes all odd central half-lengths for \(r\ge6\), even
with arbitrary private half-lengths.

## The transfer

Put \(D=2+t+t^{-1}\), \(h=D-1\). Temporarily drop the
subscript \(i\), and set \(y=t^{2n}, u=t^{2p}, v=t^{2q}\).
Use
\[
 T_i=\begin{pmatrix}
  1 & h v y\\
  u y & u v(1+(D-2)y)
 \end{pmatrix},\qquad
 W=\begin{pmatrix}1&h\\1&-1\end{pmatrix}.
\]
For the component factor \(V\) of the Jones polynomial,
\[
 \begin{aligned}
 D^r V &= A+B,\\
 A &=\operatorname{tr}\prod_{i=1}^r T_i W,\qquad
 B=(D-2)D^{r/2}\prod_{i=1}^r u_i v_i(1-y_i).                 \tag{2}
 \end{aligned}
\]
The product follows cyclic order. As with the
[tree rank formula](jones-common-divisor.md#a-polynomial-with-many-prescribed-roots),
a Jones-one knot requires \(V=1\) on every component.

To prove (2) use the [Fourier calculation](jones-square-detours.md#a-fourier-calculation-for-one-cycle)
at \(D=2^k\) with all three sets of variables independent.
Write \(\mathcal W\) for the color matrix there and
\(B_s=sI+(1-s)\mathbf1\mathbf1^t/D\). The joint color
matrix for the two incident edges at the vertex is now
\(K=B_u\operatorname{diag}(f_y) B_v\) where
\(f_y=y e_0+(1-y)\mathbf1/D\). Thus the component factor
is the trace of the product of \(K_i\mathcal W\).
On the orthogonal complement of
\(\langle e_0,\mathbf1\rangle\), \(K_i\) acts by
\(u_i v_i(1-y_i)/D\). This gives \(B\) after multiplication
by \(D^r\).

On the two-dimensional span conjugate by
\(\mathcal W/\sqrt D\), an involution. This takes \(B_s\)
to the matrix acting by one at color zero and by \(s\)
elsewhere, and takes \(D\operatorname{diag}(f_y)\) to
\((1-y)I+y\mathbf1\mathbf1^t\). In the basis
\(e_0,\mathbf1-e_0\) the resulting matrix for \(DK_i\)
is \(T_i\), and \(\mathcal W\) has matrix \(W\). This
gives \(A\). The identity at all \(2^k\) proves the
Laurent identity, which can then be specialized.

## The two largest degrees

A term of the trace chooses two bits \(a_i,b_i\) indexing
the row and column of \(T_i\). Call an edge paired when
\(b_i=a_{i+1}=1\), and let \(e\) count the paired edges.
The sign is \((-1)^e\). Moving a factor \(h\) onto every
bit one gives the following local table, with a compensating
factor \(-1/h\) on each paired edge. In fact \(W_{ba}\)
equals \(h^a(-1/h)^{ba}\). Write \(n_+=\max(n,0)\).
The local degree is \(2w+c\), and \(s\) is the coefficient
one below the local leading term of coefficient one.

| Bits | Local polynomial | \(w\) | \(c\) | \(s\) |
| --- | --- | ---: | ---: | ---: |
| 00 | \(1\) | \(0\) | \(0\) | \(0\) |
| 10 | \(huy\) | \(p+n\) | \(1\) | \(1\) |
| 01 | \(hvy\) | \(q+n\) | \(1\) | \(1\) |
| 11 | \(huv(1+(D-2)y)\) | \(p+q+n_+\) | \(1+[n>0]\) | \(1+[n=-1]\) |

Thus the degree of a choice is
\[
                \sum_i(2w_i+c_i)-e ,
\]
and its coefficient one below that degree is
\((-1)^e(\sum_i s_i-e)\). Let \(H\) be the maximum degree
over the bit choices before adding their coefficients. Put
\[
        L=\deg B=2\sum_i(p_i+q_i+(n_i)_+)+r/2+1 .              \tag{3}
\]
The leading coefficient of \(B\) is a signed unit.

For the current direction, call a vertex tied if the maximum
\(k_i\) of its four \(w\)'s is zero and is attained by a
nonempty choice as well as 00. This happens precisely in
(1) **with the displayed signs**, permitting permutation.
Indeed if two entries are positive then some \(w>0\). With
just one positive, compare it with the two negative magnitudes
in the table. Three negatives give a unique zero.

**One-sided test.** If there are no ties in the current
direction and \(H>L\), then \(V\ne1\).

First we show that a global maximum uses a local maximizer
of \(w\) at each vertex. Fix the two neighboring bits \(x,y'\)
pointing towards a vertex. The additions to \(2w\) after
including the incident edge penalties are
\[
                   0,\quad 1-x,\quad 1-y',\quad
                    1+[n>0]-x-y' .
\]
They have range at most one except when \(n>0\) and
\(x=y'=0\). In that exception a weight loss of one
could be made up only by moving from 00 to 11. But if 00
maximizes \(w\), the absence of a tie forces \(p,q<-n\),
so \(p+q+n<-1\). Hence replacing a nonmaximizer by **any**
maximizer strictly increases the degree.

At a vertex all maximizing \(w\)'s have the same \(c\).
This follows from the tie exclusion and, for \(n>0\), from
\(p,q\ne0\) precluding a tie of 11 with either singleton.
Therefore all choices attaining \(H\) have exactly the same
\(e\), so their leading coefficients add without cancellation.
In particular \(\deg A=H\). Also
\[
                           H\ge 2\sum_i k_i,                    \tag{4}
\]
since every paired edge can be charged to its starting
vertex, which has \(c_i\ge1\).

## When the maximum agrees with the unknot

Suppose \(H>L\) and \(A+B=D^r\). Now \(H=r\) and exactly
one choice attains it, with \(e\) even. We claim
\[
                        [t^{r-1}]A\le 2r-2 .                  \tag{5}
\]
Since \(B\) can add at most one, this contradicts the
coefficient \(2r\) of \(D^r\).

Call a one bit free if its partner on the next or previous
vertex is zero. Let \(f\) count free ones and \(f_i\) count
ones at neighboring vertices pointing to a zero at vertex
\(i\), so \(\sum_i f_i=f\). There is at least one one bit
because \(H>0\). We have \(e+f\ge2\). Indeed if \(e=0\)
and \(f=1\), just one singleton is present, making \(H\)
odd, whereas \(r\) is even.

The maximum itself contributes \(\sum_i s_i-e\) to
\([t^{r-1}]A\). A choice with degree \(r-1\) still maximizing
each local \(w\) has one more paired edge and contributes
minus one. Every other choice at degree \(r-1\) must differ
from the maximum at just **one** vertex. Replacing a
nonmaximizing \(w\) strictly improves the degree and so must
return the unique maximum.

At a vertex \(i\) count only changes that drop the degree
by one and preserve the sign. Let \(F_i\) be their number.
We prove
\[
                           s_i+F_i\le 2-f_i .                  \tag{6}
\]
All comparisons keep the neighboring bits fixed.

* From 00, either singleton is available only if its bit
  is unblocked by the neighbor. The change to 11 requires
  \(n<0\) and both bits unblocked. Indeed \(n>0\) would
  give an even degree change at the same sign, and two
  paired edges would cost too much. With both bits free
  the three changes cannot all contribute since
  \(p+n=q+n=p+q=-1\) has no integer solution.
* From 10 or 01, the only possible favorable change is to
  11 with \(n>0\) and the unused bit unblocked. Switching
  singleton has even degree change at fixed sign. Going
  to 00 loses at least one unit of \(w\) as well as the
  singleton's bonus.
* From 11, dropping a single bit cannot contribute. At
  fixed sign this would remove no paired edge and cannot
  increase the bonus to offset a weight loss. Moving to
  00 can contribute only with \(n<0\), two paired edges
  and \(p+q=1\). If \(n=-1\), one of \(p,q\) is at least
  two. The corresponding singleton then has weight at
  least one and removes a paired edge, contradicting
  maximality of 11. Thus when \(s_i=2\) no change contributes.

This proves (6). Summing gives
\([t^{r-1}]A\le2r-e-f\), proving (5) and the one-sided test.

## Combining the two ends

Now suppose (1) is absent with either sign. Denote quantities
for the original and simultaneously negated weights by
superscripts \(+,-\). The latter evaluate the reciprocal
polynomial. At each vertex
\[
  (k^+-w^+_{11})+(k^--w^-_{11})=k^++k^--|n|\ge1 .
\]
Indeed assume \(n>0\) by choosing direction. A positive
\(p\) or \(q\) gives \(k^+\ge n+1\). If both are negative,
use \(k^+\ge n+p\) and \(k^-\ge-p-q\). Consequently
(3) and (4) give
\[
       (H^+-L^+)+(H^--L^-)\ \ge\ 2r-(r+2)=r-2>0 .
\]
At least one direction passes the one-sided test. This
proves the theorem when all ties are excluded. We now explain
why vertices with equal private lengths do not need that
exclusion.

## Removing runs of equal private lengths at a tie

The only tied triple with \(p=q\) in the current direction
is \((n,-n,-n)\), \(n>0\). Call this a double tie. Its matrix
has an exact triangular form. Set
\[
     F=1+(D-2)t^{-2n}+t^{-4n},\qquad x=1-F/D .
\]
Then
\[
     WT/D=\begin{pmatrix}1&h(1-x)\\0&x\end{pmatrix}.
\]
These triangular matrices multiply by multiplying their
parameters \(x\). If the whole cycle consists of double ties,
\(A=D^r(1+\prod x_i)\) has leading coefficient two, while
\(L<r\). Thus \(V\ne1\).

Otherwise delete all \(m\) double ties in this direction.
Between two remaining vertices a run of \(j\) deleted ones
changes the intervening \(W\) in the trace, after extracting
\(D^j\), to
\[
    \begin{pmatrix}1+h(1-X)& hX\\X&-X\end{pmatrix},
    \qquad X=\prod_{\text{run}} x_i
            =1-jt^{-1}+O(t^{-2}) .
\]
The four degrees and leading signs are unchanged. Only the
00 edge entry changes its leading magnitude, to \(1+j\).
Compute \(H\) on the shortened cycle and add \(m\) for the
factor \(D^m\). Keep \(L\) from the original triples.

Suppose all remaining vertices are untied. With just one
remaining vertex, the four additions to \(2w\) after its
edge penalty are \(0,1,1,[n>0]\). The same maximum argument
works, but \(H=r\) is impossible. The local maximum contributes
zero if \(k=0\) and at least two otherwise, whereas \(r-m=1\).
With two or more remaining vertices the proof of (4) applies
unchanged, with no weight lost at a deleted vertex since
its \(k\) is zero.

For (5) again suppose the leading coefficient is one and
\(H=r\). There is a unique maximum. Every edge representing
a nonempty run must see at least one incident one bit, since
otherwise the leading magnitude is greater than one. In that
maximum the change of edge factors contributes \(-m\) at the
next degree, and \(D^m\) contributes \(2m\).

Could a change counted in (6) gain a multiplier \(1+j\) on
an edge? None can expose a new 00 edge. The favorable changes
from an empty choice or singleton only add bits. The change
from 11 to 00 requires both neighboring bits to be one.
All the negative contributions can still be discarded. For
\(m>0\) there is at least one active bit, so \(e+f\ge1\)
and the new bound is
\[
        [t^{r-1}]A\ \le\ 2(r-m)-e-f+m\ \le\ 2r-2.
\]
This proves the same one-sided test after the deletions. The
comparison of the two ends still works because (4) holds
with the original \(k_i\). Thus if \(V=1\) there must be
a tie with unequal private lengths, as claimed.

## Checks and boundaries

The [script](../scripts/jones-cycle-squares.py) computes (2)
by matrix multiplication. It can also compute \(H,L\) and
the signed multiplicity at \(H\) using only integer operations,
keeping the best score and signed count for each initial and
current bit. It first removes runs of double ties.
An orientation with remaining ties may have cancellation
at \(H\). Pass a double dash before any negative initial
entries. The script compares (2) to block contraction at
cycle lengths four and six and also to the direct binary
sum at length four.

~~~sh
python3 -S scripts/jones-cycle-squares.py --self-test
python3 -S scripts/jones-cycle-squares.py --ends -- 3,-1,-1 -4,1,1 1,1,-2 -2,-1,1
~~~

For an example attaining (5), repeat twice the five triples
\((1,1,-1)\) followed by four copies of \((1,-2,-2)\).
In the displayed direction there are no ties, \(H=10\) and
\(L=-38\). The top of \(A\) is \(t^{10}+18t^9\), giving
\(V(t)=1-2t^{-1}+O(t^{-2})\) at infinity.

[Lean](../Proofs/JonesCycleSquares.lean) checks the description
of ties, strict improvement, equality of local bonuses, the
three bounds in (6), the triangular composition rule and the
arithmetic of the degree and coefficient inequalities. The
transfer and the passage from
local changes to cyclic choices are paper arguments.
The theorem gives a necessary condition. It makes no claim
that ties produce a knot with Jones polynomial one.
