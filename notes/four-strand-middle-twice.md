# Two middle crossings and the odd part of the trace

**Theorem (paper proof).** Suppose a four-braid word has at most two
occurrences of its middle generator, counting both signs. If the
closure is a knot with unit Jones polynomial, it is trivial.

Together with the [end-generator theorem](four-strand-two-crossings.md),
a counterexample on four strands would require at least three
occurrences of **every** generator in **every** conjugate word.
The [two-run theorem](four-strand-middle-powers.md) allows both
middle occurrences to be replaced by arbitrary signed powers.

Write \(a,b,c\) in order, and \(A,B,C\) for the inverses.
With no \(b\) the permutation preserves the two sides. With one,
cycle to \(a^p c^q b^s,\ s=\pm1\). The single insertion formula
below gives \(T=(H+y^p)(H+y^q)(1+(y^s-1)/L)\). Since
\(L=-(y-1)^2/y\), the linear term at \(y=1\) is \(-spq(y-1)\).
The target has linear coefficient of absolute value one, so both
powers have absolute value one and the word destabilizes.

With two middle crossings we can mirror, cycle and interchange \(a,c\)
to write the braid
\[
                        a^e c^u b\, a^r c^v b^s,\qquad s=\pm1 ,
\]
where \(e\) is even and \(r,u,v\) are odd. Indeed the number of odd
outer powers is odd, and with just one the permutation fixes an end.
For \(s=-1\) we may also insist that writhe \(w>0\). To arrange both
conventions in that case, first mirror to positive writhe and start
with the positive middle crossing first among the two. Reversing the
whole word and cycling interchanges the two outer blocks while keeping
the middle signs in order. The closure type is unchanged as an
unoriented knot.

### A short reduction

For \(s=1\) it suffices to find a **positive** unit outer power.
For \(s=-1\) either sign of unit outer power suffices.
Indeed with \(u=1\) and last crossing positive,
\[
                 b a^r c^v b=(b a^r b)(B c^v b)=b a^r b c b^v C .
\]
The final \(C\) cancels \(c^u\) cyclically through \(a^e\).
The same argument works if the first middle crossing is negative
by changing the initial \(b\) on both sides to \(B\).
Mirror to handle \(u=-1\) with last crossing negative. We can
place any chosen unit at \(u\) by cycling and swapping ends,
and can choose which middle crossing precedes it by reversal.
Now there is just one \(c\), so use destabilization and
[three-strand detection](three-strand-automatic-detection.md).

### A symmetric trace calculation

Let
\[
   y=-t,\quad L=2-y-y^{-1},\quad H=L-1,\quad
   S=e+r+u+v=w-1-s,\quad j=-(w+1)/2,\quad T=(1-y)(-y)^j .
\]
Let \(x=(e,r,u,v)\) be a list, counting repetitions.
Write \(P=e+r,\ Q=u+v,\ U=(H+y^P)(H+y^Q)\), and put
\[
 \begin{split}
    N={}&H(L^2-3L+3)+y^S\\
       &+H\left((L-2)\sum_i y^{x_i}
                            +\sum_{i<k}y^{x_i+x_k}\right).
 \end{split}
\]
The [four-strand trace](four-strand-trace-formula.md) for unit Jones
reduces to
\[
            T=\left(1+\frac{D+D'}L\right)U+\frac{D D'}{L^2}N,
               \qquad D=y-1,\quad D'=y^s-1 .                          \tag{1}
\]
Here is a derivation directly from the two nontrivial blocks.
Each generator is \(1+(y-1)P_i\) for a rank-one idempotent.
For adjacent indices \(P_i P_k P_i=P_i/L\) by the Burau rows.
In dimension three \(P_1P_3=P_3P_1=0\), while in the folded block
\(P_1=P_3\). Consequently sandwiching \(a^e c^u\) between two
\(P_2\)'s gives \(P_2\) multiplied by
\[
         1+(y^e+y^u-2)/L,\qquad 1+(y^{e+u}-1)/L
\]
respectively. The weights of these blocks are \(H,1\).
With neither middle idempotent inserted, adding the constant block
\(L^2-3L+1\) gives \(U\). With one insertion, sandwich the merged
outer block with exponents \(P,Q\) to obtain \(U/L\) after weighting.
With both, multiply the two sandwich scalars within each block and
weight. The result is \(N/L^2\). This proves (1).

In particular for opposite signs the term in \(U\) disappears and
\(LT=N\), fully symmetric in the four outer powers. For equal signs
we have \(LT=(y-y^{-1})U-yN\). In either case put \(h=1+s\).
After solving for the sums in \(N\) the two equations take one form
\[
 (y+y^{-1})\sum_i y^{x_i}
       -\left(y^{e+r-h}+y^{u+v-h}
                  +(y^e+y^r)(y^u+y^v)\right)=F ,                      \tag{2}
\]
where
\[
 F=L^2-3L+3+
 \begin{cases}
       (y^S-LT)/H &s=-1,\\
       -(1-y^{-2})H+(y^{S-2}+LT/y)/H &s=1 .
 \end{cases}
\]
Thus only two pair sums are shifted for equal signs.

### Reading off three exponents

Let \(F_o,F_e\) keep the odd and even exponents respectively.
Taking the odd part of (2) and dividing by \(y^e\) gives
\[
                y^{r-h}+y^u+y^v=y+y^{-1}-y^{-e}F_o .                  \tag{3}
\]
The right side must be a sum of three monomials with coefficient
one, allowing repeats. The even part to be checked is
\[
    (y+y^{-1})(y^r+y^u+y^v)-y^{u+v-h}-y^{r+u}-y^{r+v}=F_e .            \tag{4}
\]
By the [writhe bound](four-strand-unitary-obstruction.md), the table
below covers all possibilities. It follows by substituting the nine
choices in \(F\), or multiplying through by \(H\).
The final column lists the only possible \(e\) from nonnegativity
in (3). A positive term of \(F_o\) must shift onto \(y\) or
\(y^{-1}\), and coefficient two is impossible.

| \(s\) | \(w\) | \(F_o\) | \(e\) |
|---|---|---|---|
| \(-1\) | 1 | \(-y\) | arbitrary |
| \(-1\) | 3 | \(y^{-1}-2y\) | \(-2,0\) |
| \(-1\) | 5 | \(y^{-3}-y^{-1}-y^3\) | \(-4,-2\) |
| 1 | \(-5\) | \(2y+y^{-5}-y^{-7}-y^{-3}-2y^{-1}\) | none |
| 1 | \(-3\) | \(y-y^{-1}-y^{-5}\) | \(0,2\) |
| 1 | \(-1\) | \(y^{-1}-2y^{-3}\) | \(-2,0\) |
| 1 | 1 | \(-y^{-3}\) | arbitrary |
| 1 | 3 | \(-y^{-1}\) | arbitrary |
| 1 | 5 | \(y^{-3}-2y^{-1}\) | \(-4,-2\) |

For \(s=-1\) one of the baseline terms \(y,y^{-1}\) always
survives. Since \(h=0\), there is a unit outer power as required.

For \(s=1\) and \(w=-3,-1,5\), read the exponents on the right of
(3), add two to the one chosen for \(r-h\), and discard the cases
with a positive unit power. Up to exchange of \(u,v\) the following
are all that remain. The last column gives the lowest term of the
left side of (4) minus the right side, computed from the displayed
\(F\). All are nonzero.

| \(w\) | \((e,r,u,v)\) | lowest term |
|---|---|---|
| \(-3\) | \((0,-3,-1,-1)\) | \(y^{-6}\) |
| \(-3\) | \((2,3,-7,-3)\) | \(-y^{-12}\) |
| \(-1\) | \((0,3,-3,-3)\) | \(-y^{-8}\) |
| 5 | \((-4,5,-1,3)\) | \(-y^{-4}\) |

Finally for \(s=1,\ w=1,3\) we have \(F_e=2+y^2\).
To avoid a positive unit power in (3), the term \(y\) has to
supply \(r-h\), so \(r=3\) and we may take \(u=-1\).
For arbitrary \(v\) the difference in (4) factors as
\[
                   (y-y^v)(y^3+y^{-3}-y-y^{-1}) .
\]
Thus \(v=1\), again providing the required crossing.
This proves the theorem without enumerating any braid words.
