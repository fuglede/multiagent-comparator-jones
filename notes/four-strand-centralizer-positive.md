# The remaining one-sign lists with a single outside crossing

This completes the [half-twist centralizer theorem](four-strand-centralizer.md).
Use (1), (3), (4), (6), (8) and (9) there. Take \(h=1,k=0\),
so \(r\) is even and the internal list has odd positive length.
As before, the [range argument](four-strand-centralizer-balanced.md)
shows that if the standard trace goes outside \(I_w\) then
both extreme coefficients are equal, of magnitude one, and their
degrees add to \(w\). The [mixed proof](four-strand-centralizer-mixed.md)
explains the magnitude and span assertions used here.

## Negative powers

Here \(Q=A>0,\ P=0\), and the high degree of \(T\) is \(R+1\).
If \(T\) is supported on \(I_w\), then \(R\ge2Q-2\). The writhe
bound gives \(Q\le2\). This leaves \(r=2\), with \(Q=1,R=0\)
or \(Q=2,R=2\). The words for \(X\) are \(b^{-1}L^{-1}b\)
and \(LbL^{-1}b\), respectively.
Otherwise the folded degree calculation (5) applies since the
seam 1 has two negative neighbors and cannot cause a tie.
The high degree gives \(R=r\). At the low end \(M_{22}\),
\(M_{11}/2\) and \(y^{S+R}/2\) sum to coefficient \(-1\)
at \(R-Q\), so the span gives \(A=r\). This is
[the negative run reduction](four-strand-centralizer-single.md#negative-internal-list).
In every case at most two letters \(c^{\pm1}\) remain.

## Positive powers and a small integer

Now \(P=A>0,\ Q=0\). Put
\[
  N=A+R,\quad E=A-r+1,\quad g=e+r=(N+1-E)/2,\quad \eta=(-1)^g .
\]
In particular
\[
          A=3N+1-w,\qquad
          X=\Delta^g b^{-1} L^{n_1-1}b^{-1}\cdots
                            L^{n_{r-1}-1} b^{-1} L^{-1}.            \tag{1}
\]
The word follows from \(K=\Delta b^{-1}L^{-1}\).
We prove that \(N\le3\), then use a small exact certificate.
The determinant test used throughout is
\[
 \mathcal D=(2N+1)(2-\tau)+c_0-4(-1)^{(w-3)/2}=0,                  \tag{2}
\]
with \(c_0\) the lower left entry in the integral fold of \(X\)
and \(\tau\) the integral folded trace of \(aX\).
See [the determinant calculation](four-strand-centralizer-defects.md#the-determinant-rules-out-this-last-row).
In (1) the integral matrices of \(L,b,\Delta\) are the shears
of parameters \(2,-1\) (upper, lower, respectively) and \(-I\).

Assume \(N\ge4\), so \(A\ge10\).
Call an internal power long if it exceeds one, and let \(m\)
count the long powers. If there is at most one, with excess \(E\)
at position \(i\), multiplication in (1) gives
\[
     c_0=\eta(r+2E i(r-i)),\qquad
     \tau=\eta(2-r+2E(r-i(r-i))).
\]
With no long power one may take any \(i\).
For \(2\le i\le r-2\), \(i(r-i)\ge r\), so \(\tau/\eta\le-2\)
and \(c_0/\eta>4\), impossible in (2). This handles \(m=0\)
as well since then \(r=A+1\). If \(r=2\) use
\(c_0=2\eta A,\ \tau=2\eta(A-1)\) to exclude it.
For a single long power at an end with \(E=1\),
\(\tau=\eta(4-r)\) and \(r=A\ge10\), again impossible.
Thus \(r\ge4\) and for \(m=1\) we have an end power at least three.

## Both ends of the standard trace

Write its high degree as \(N+1-\delta\), and the low as \(R+J\).
The following high coefficients follow from (8), (9) of the
centralizer theorem:

* For \(\eta=1\) the high degree is \(N+1\) with coefficient 1.
* For \(\eta=-1\) the coefficient at \(N+1\) cancels, leaving
  \(2-(1+m)=1-m\) at \(N\). Thus \(m>2\) is impossible by the
  range argument, and for \(m=2\) we have \(\delta=1\).
* For \(\eta=-1,m=1\), the next coefficient at \(N-1\) is
  \(-1\), giving \(\delta=2\). Indeed \(M_{11}\) after division
  by \(-y^N\) starts \(1+4/y+10/y^2\); \(M_{22}\) after division
  by \(2y^N\) starts \(1+3/y\). For the former the second-order
  coefficient of the all-upper path is \(2r^2\). The \(r-2\)
  unit flips give \(-4(r-1)(r-2)\) in total at this order, and
  two flips give \(2(r-3)^2\) since adjacent flips contribute two
  and separated flips four. The single long power is at least
  three and at an end. For the latter use the
  [next-coefficient rule](four-strand-centralizer-single.md#a-second-coefficient-rule)
  at infinity with one switch pair and one unit boundary contact.

Each high degree is outside \(I_w\) except possibly \(N=4,w=3\)
in the last case. For that exception \(A=10\) and \(E\) is odd.
Substitution of \(E=1,3,5,7,9\) at an end in (2) gives respectively
\(100,-32,20,80,-124\), all nonzero.
Hence the high coefficient is \(\eta\) in all remaining cases,
and centering the degrees gives
\[
                           J=N+\delta\ge4.                         \tag{3}
\]

Use \(t_L,t_R,t_0,\alpha\) of the
[low recursion](four-strand-centralizer-mixed.md#both-ends-positive).
Equation (2) of that calculation applies to these lists as well.
Since \(M_{22}\) starts at degree \(R\) with coefficient \(\eta\),
and \(A=3N+1-w>N+\delta\), we now require
\[
                      1-t_Lt_R/t_0=y^J+O(y^{J+1}).
\]
Only one end can be a unit since the linear coefficient on the
left is one minus the number of unit ends. Thus exactly one end
is a unit. Reverse so the first \(i\ge1\) powers are ones followed
by a long power. Put \(u=i+1\) and let \(B\) be the last power.
The differences \(t_L/t_0-1,\ t_R-1\) start with \(-y^u,y^B\),
respectively. Hence \(B\ge u,\ J\ge u\), with \(J=u\) for \(B>u\).

## Reducing the folded trace

As in the [mixed proof](four-strand-centralizer-mixed.md#the-same-initial-run-in-the-fold),
the list of powers between folded half twists is
\(2n_1,\ldots,2n_{r-1},1\). Absorb the seam 1 and then the
new 1 repeatedly, \(u\) times in total. For \(m\ge2\) this leaves
\(2n_u-1\ge3\) and \(2B-u\ge2\) at the seam.
For \(m=1\) the last removal has the same neighbor on each side.
It subtracts two there, by cycling, leaving the single exponent
\(2B-u-1\ge2\), since \(u=r-1\ge3\). All remaining powers
are at least two. They have sum \(2A+1-3u\), with \(r-u\)
half twists. The folded degree proof and the trace span now give
\[
 \begin{split}
   \operatorname{span} U&=2A+1-r-2u,\\
   E&=3+2u-\delta-J,\qquad g=J-u-1.                               \tag{4}
 \end{split}
\]

For \(m=1\), \(E=B-1\ge u-1\), giving \(0\le J-u\le4-\delta\).
Also \(r=u+1\) so
\(w=1+3N-A=u-2-2\delta+4(J-u)\).
If \(\eta=1\), \(J-u\) is odd, and \(w\ge u+2>3\).
If \(\eta=-1\), \(\delta=2\) and \(J-u\) is even.
The only possibility is \(J=u,\ w=u-6=N-4\), hence \(N=5,7\).
The left side of (2) before the final subtraction is \(12,20\)
respectively, impossible.

## Two or more long powers

Now \(E\ge B\ge u\), hence \(0\le J-u\le3-\delta\).

For \(\eta=1\), \(J-u=1,3\) and \(B=u\). The ratio of the
coefficient one place below the high end to the high coefficient
in \(T\) is \(m\), since (9) contributes \(1+m\), the other
outside term adds one, and \(M_{22}\) subtracts two.
In \(U\) the corresponding ratio counts powers strictly exceeding
two in the reduced list. Indeed the preferred path stays upper,
each diagonal factor gives one, and exactly the flips at a two
give a loss of one degree and relative coefficient \(-1\).
There are at least two positions in this list. Thus the ratio
is \(m-1+[u>2]\). Equation (6) requires the standard ratio
to exceed the folded one by one. This forces \(u=2\).
Since \(N=J\ge4\), we need \(N=5,\ E=2,\ r=15-w\).
The list is \(1,2\), followed by \(r-4\) ones and a final 2.
For \(w=3,1,-1,-3\) the defects (2) are \(36,44,52,60\).

For \(\eta=-1\) we need \(m=2,\delta=1\), and \(J-u=0,2\).
Let \(z=n_u\). From (4) and \(E=z+B-2\) there are three rows:
\[
 \begin{array}{c|c|c|c}
 g&u& z&B\\\hline
 -1&N+1&2&N+3\\
 -1&N+1&3&N+2\\
  1&N-1&2&N-1 .
 \end{array}
\]
Here \(B>u\) in the first two rows, since equality would give
\(J>u\). In (1) the centralizer factor is
\[
 X=\Delta^g b^{-u}L^{z-1} b^{-(r-1-u)} L^{B-1} b^{-1} L^{-1},
 \qquad r=3N+2-w-E .
\]
The resulting (2) in the three rows is
\[
      c_w,\qquad c_w+4(w+3)N-4N^2,\qquad -c_{-w},
 \quad (c_3,c_1,c_{-1},c_{-3})=(44,36,12,4).
\]
One can verify these polynomials by multiplication or by five
values, since there are at most three affine factors before the
final linear multiplier. None vanishes at an integer \(N\ge4\).
The middle row has nonsquare discriminant for \(w=3,1\) after
division by four, and positive root 3 or 1 for \(w=-1,-3\).
This concludes the proof of \(N\le3\).

## Small values and explicit unknot witnesses

Use the [exact certificate](../scripts/four-strand-centralizer-positive.py)
by running

```sh
python3 -S scripts/four-strand-centralizer-positive.py
```

Since \(A\ge1\) and \(w\ge-3\), \(N\ge-1\).
At \(N=-1,0,1,2,3\) and each allowed writhe, the value
\(A=3N+1-w\le13\) is fixed. Take all compositions of \(A\)
of odd length up to reversal, since [reversal is allowed](four-strand-centralizer-single.md).
For clarity the script uses just integral two-by-two shears for (2).
It multiplies \(\Delta^e K L^{n_1} K\cdots L^{n_{r-1}}K\)
with \(e=(N-A-r)/2\). The 17 surviving lists are tested with
the exact Laurent [four-strand equation](four-strand-outer-transfers.md#solving-for-all-parameters-from-a-single-braid).
Thirteen pass. The program also checks the polynomial calculations
and exceptional values in the large-\(N\) proof.

For each of the thirteen the certificate contains a fixed conjugating
word and an index into the [unknot list](four-strand-unknot-classes.md)
at that writhe and trace. It builds the corresponding unknot \(d\).
Let \(z\) be the braid obtained by cycling the last \(L^{-1}\)
in (1) to the front of \(\beta\). For the stored word \(g_0\)
it verifies
\[
           \beta=L z L^{-1},\qquad z g_0=g_0 d .
\]
These are braid equalities by the
[faithful Artin action on the free group, §1.3](https://www.numdam.org/article/AMBP_2011__18_1_15_0.pdf#page=10).
The check compares freely reduced images of all four generators.
Thus the short part uses only the fact that the listed representatives
are unknots. It does not depend on completeness of the unknot list
or on faithfulness of Burau. No search for conjugators is part of
verification.
