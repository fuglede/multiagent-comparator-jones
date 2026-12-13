# Finishing the mixed single-crossing case

Use the notation of the [three-case reduction](four-strand-centralizer-mixed.md).
We retain \(\alpha=(1+y)/2\), \(t_0=(1+y)/(1+y^2)\),
\(C=1/(\alpha t_0)\), and \(N=J\).
Write \(f^*=f(1/y)\) on entries. The reciprocal trace condition
is more precise than just equality of extreme coefficients.
Since \(\det M=y^{w-1-N}\), unitarity gives
\(y^{w-1-N} M_{11}^*=M_{22}\). Use the
[four-strand determinant](four-strand-centralizer-balanced.md#no-outside-powers)
in \(1-y^w-T+y^w T^*\). Substitution gives
\[
  (1-\alpha y^N)M_{22}+(\alpha-y^{N+1})M_{11}
           = F_w-\alpha y^N+\alpha y^{w-N-1},                       \tag{7}
\]
where \(F_w=1-y^w-(1-y)(1+y^2)(-y)^{(w-3)/2}\).
Here is the useful low part of \(F_w\).

| \(w\) | \(3\) | \(1\) | \(-1\) | \(-3\) |
|---|---:|---:|---:|---:|
| first term | \(y\) | \(y^{-1}\) | \(-y^{-2}\) | \(-y^{-2}\) |

In fact at \(w=-3\) the \(y^{-3}\) terms in \(1-y^w\) and
the determinant cancel.

By (2) of the reduction, the left side in (7) equals
\[
  (1-y^{N+1}/\alpha) M_{22}
    \left(\frac{1-\alpha y^N}{1-y^{N+1}/\alpha}
                       -\frac{t_Lt_R}{t_0}\right)
                 +O(y^{N+Q}).                                     \tag{8}
\]
This error order is \(R-Q+A=N+Q>0\). In particular the first
difference of the two ratios at order \(d\) gives the coefficient
at degree \(N-P+d\) by multiplying by \(2\lambda\), whenever
this degree is nonpositive.

## Two exact identities

Use a superscript on \(f_1\) for iteration. In the first row
of (6), \(N=i\), and the following two reference inputs make
the parentheses in (8) vanish exactly:
\[
    t_L^\circ=f_1^i(\alpha),\qquad
    t_R^\circ=f_{i+1}(t_0).
\]
In the second row, \(N=i+1\), use instead
\[
    t_L^\circ=f_1^i(f_2(t_0)),\qquad
    t_R^\circ=f_{i+1}(\alpha).
\]
Indeed the respective formulas for the left side are
\[
 \frac{f_1^i(\alpha)}{t_0}
       =\frac{1-\alpha y^i}{1-y^{i+1}t_0},
 \qquad
 \frac{f_1^i(f_2(t_0))}{t_0}
       =\frac{1-y^{i+1}/t_0}{1-y^{i+2}/\alpha}.
\]
Check the initial cases by substitution, then apply \(f_1\)
to pass from \(i\) to \(i+1\). Multiplying by the respective
right input cancels the extra factor.

We compare the actual inputs using (4) of the reduction.
Here are the first-difference rules used below.

* For a run of \(j\) negative units starting with input of constant
  term 1 instead of the fixed point \(\alpha\), the difference
  starts at \(+y^j/4\). The first step halves the initial
  coefficient \(1/2\), all subsequent ones preserve it.
* A doubled negative step instead of a negative unit, with all
  preceding steps negative units, gives \(+y^z/2\) if the first
  double is at position \(z\) in the list read from that end.
  Indeed \(f_{-2}(t)=1/C+O(y^2)=1/2+y+O(y^2)\) for any unit
  input and the comparison value is \(\alpha\).
* A positive unit run with a negative step after it starts
  with input difference \(-1/2\) from \(t_0\). A positive double
  instead of a unit gives first difference \(-y\). Each preceding
  positive power transports a difference without altering its
  coefficient, adding its magnitude to the order.

## First row of (6)

The list starts with \(i\) ones, followed by \(j\) negative powers
and \(k\) positive powers. Here \(N=i,\ E=i+1\).

If \(B=i+2\), all powers other than the last are units. Then
\(P=2i+k+1,\ k=j+i-w\), and \(\lambda=1\).
Compared with the first reference pair, \(t_R\) differs by
\(-y^{i+1}\) to leading order, and \(t_L\) by \(+y^{i+j}/4\).
The left side of (7) thus starts at degree \(-k\) with
coefficient \(2-[j=1]/2\). The monomial part on the right
begins at \(w-i-1=j-k-1\).
For \(w=-3,-1\), it lies strictly below the first term of
\(F_w\), so the coefficient at the first possible degree
\(-k\) is at most \(1/2\). This holds for \(w=3\) as well.
For \(w=1\) the exceptional coincidence \(k=1\) requires \(i=j=1\).
In that case \(N=1,\ B=3,\ j=k=1,\ e=-3\).
We return to this case below.

Now \(B=i+1\), with just one further extra unit of absolute
exponent. Suppose first it is in the negative run at position
\(z\), counted from the left. Then
\[
         P=2i+k,\quad k=j+i+2-w,\quad \lambda=-1 .
\]
The two differences from the references begin with
\(+y^{i+z}/2,\ -y^{i+k}/2\) respectively. Since \(z\le j\le k\),
if \(z<k\) the first degree on the left of (7) is
\(z-k\le w-i-2\). It is negative and strictly earlier than the
right side by the table. Thus \(z=k=j,\ i=1,\ w=3\).

Suppose instead the extra unit is at position \(z<k\) in the
last positive run, counting from its start. Here
\[
         P=2i+k+1,\quad k=j+i-w,\quad \lambda=1 .
\]
The left and right differences start with \(+y^{i+j}/4\) and
\(-y^{i+k+1-z}\), respectively. Thus their contributions
in (7) have coefficients \(-1/2,2\) at degrees
\(w-i-1,-z\), respectively. Compare the earlier degree, adding
the coefficients in a tie. Below zero the right side starts
with \(+1/2\) at \(w-i-1\) unless \(w=i=1\), when it starts
with \(3/2\) there. If \(w-i-1\ge0\), the term at \(-z\)
already contradicts (7). Thus \(i=w=1,\ z=1,\ k=j\).

## Second row of (6)

Put \(a_0=l-i\ge1\). The left positive run starts with \(i\)
ones and a power of at least two. The last positive run consists
solely of \(B=i+1=N\). Since \(E=i+2\) there is one extra unit
after counting the left double and the last power.

If in the negative run, say at position \(z\) counted from the
**right**, then \(P=2i+a_0+2,\ a_0=j+N-w+2\).
Compared to the second reference pair, \(t_L\) differs first
at order \(N+a_0\) with coefficient \(-1/2\), and \(t_R\) at
\(N+z\) with coefficient \(1/2\).
Thus the first degree on the left of (7) is \(z-a_0\le w-N-2\),
negative and strictly earlier than the right side.

If in the left positive run, count its position \(z\) from the
first nonunit, allowing \(z=1\) for a triple there.
Then \(P=2i+a_0+3,\ a_0=j+N-w,\ \lambda=1\).
The differences start with \(-y^{N+z}\) and \(+y^{N+j}/4\).
For \(z=1\) use \(f_3(t)-f_2(t_0)=-y^2+O(y^3)\).
The contributions in (7) are \(2,-1/2\) at degrees
\(z-a_0-1,\ w-N-1\), respectively. The former is negative.
The same comparison as for a positive extra in the first
row is impossible since now \(N\ge2\).

## Third row of (6)

Here the first long power is 2 at position \(i+1\), the last
is \(u=i+1\), and all other powers are units. We have \(k\ge2\),
\(N=u+1,\ E=u\). Expand (4) of the reduction one order further:
\[
 \begin{split}
 t_L/t_0 &=1-y^u+(3-[l=i+1]/2)y^{u+1}+O(y^{u+2}),\\
 t_R &=1+y^u+(-3-[k=2]/2)y^{u+1}+O(y^{u+2}).
 \end{split}
\]
For the first line use the second reference formula above.
The input to the double has constant \(1/2\) instead of 1
precisely when \(l=i+1\). This difference travels through the
double and \(i\) initial ones to order \(u+1\).
For the second, the input to \(f_u\) begins
\(1+(1-[k=2]/2)y\), and \(C-1=1-4y+O(y^2)\).
Since \(u\ge2\), (3) of the reduction gives
\[
                        [l=i+1]+[k=2]=1.                          \tag{9}
\]

Compare the coefficient just below the highest, divided by the
highest coefficient. Call these ratios \(t_1,u_1\) for \(T,U\).
We need \(t_1=1+u_1\) by the Jones trace equation. Indeed the
high degree of \(T\) is \(N+Q+1\ge5\).
For \(T\) let \(b_0=[l=i+1]\). We claim
\[
               t_1=5-b_0-[j=1],\qquad
             1+u_1=5-b_0-[j=1]+[u>2].                            \tag{10}
\]

For \(M_{11}\) at the high end use the same second-coefficient
rule (11) as at the [low end](four-strand-centralizer-single.md#a-second-coefficient-rule)
with preferred states reversed at the internal powers. Indeed
the normalized diagonal entries are again signed \(1+2/y+\cdots\)
and the switch product starts with \(-2(1+2/y+\cdots)\).
There is one switch pair and \(r-3\) units, so the first two
terms of that rule total four. The positive runs contribute
\(2-b_0\) in contacts with the negative run. The latter contributes
\(2-[j=1]/2\). Passing to \(T\) adds one from \(1+y\), subtracts
four from the leading \(M_{22}\), and adds \(-[j=1]/2\)
from \(y^N\), since \(\lambda=-1\) by \(N=E+1\).
This gives the first formula.

For \(U\) after the \(u\) fold reductions, the two positive
exponents at the seam are 3 and \(u\), and the rest have
magnitude two. Let \(r'=r-u\). In the normalized \(K_2\)
of the [folded calculation](four-strand-centralizer.md#the-folded-ends)
both diagonal factors and the switch product have relative
second coefficient one. With two switches this gives \(r'-1\)
before other paths. A single power of magnitude two flanked by
the same sign can flip its state for a loss of one degree,
contributing \(-1\) relatively. These are all losses of one
since each change costs at least one. Thus \(1+u_1\) counts
the positions which are not such flippable twos. The negative
run contributes \(2-[j=1]\). The positive run has two boundary
positions. The 3 is interior unless \(l=i+1\), and \(u\) is
interior since \(k\ge2\) and contributes one more if \(u>2\).
This gives (10). Consequently \(u=2,\ i=1\).

### The determinant rules out this last row

For any word \(aX\) under consideration let \(c_0\) be the lower
left entry of the integral fold of \(X\) at \(y=1\) and \(\tau\)
the trace of the integral fold of \(aX\). Then
\[
                  (2N+1)(2-\tau)+c_0=4(-1)^{(w-3)/2}.             \tag{11}
\]
Indeed, return to the basis \(\xi,e_1-y e_3,e_2\) before
diagonalization. The matrix of \(X\) has blocks \(y^N,M_0\),
and \(a\) has rows
\((\alpha,(y-1)/2,1/2), ((y-1)/2,\alpha,1/2), (0,0,1)\).
At 1 the plane matrix \(M_0\) is the integral fold of \(X\)
conjugated by \(\operatorname{diag}(1,2)\) on the left,
by the two generators. Divide column one of \(I-B_{aX}\)
by \(1-y\) and evaluate at 1. Its entries are
\(N+1/2,1/2,0\). The first cofactor is \(2-\tau\) and the
second is \(c_0\), by the other two columns. The determinant
identity gives (11).

Here \(N=3\), one of \(l,k\) is two by (9), and the other
is \(j+6-w\) by (1). We have \(e=-l-k\), and collecting unit
runs gives
\[
      X=b^{-2} L b^{2-l} L b^{j+1} L b^{1-k} L b^{-1}L^{-1}.
\]
In both cases substituting the integral matrices
\(L=\left(\begin{smallmatrix}1&2\\0&1\end{smallmatrix}\right)\),
\(b=\left(\begin{smallmatrix}1&0\\-1&1\end{smallmatrix}\right)\)
and \(\tau=\operatorname{tr}(X)+c_0\) gives
\[
             7(2-\tau)+c_0=-12j^2-(3-w)(12j+8).
\]
This is at most \(-12\), impossible.

## A common braid reduction for the first row

Every remaining pattern has
\[
                  X=b^{-1}L\,Y\,L b^{-1} L^{-1}
\]
where \(Y\) has at most two letters \(L^{\pm1}\) apart from powers
of \(b\). Here is the full list, with the run lengths \(j,k,l\)
as in the reduction.

| Case | Internal list in run notation | \(Y\) |
|---|---|---|
| First row, \(B=i+2\) | \(1,-1,3\) | \(b L^{-1}b^{-1}L\) |
| First row, negative extra | \(1,(-1)^{j-1},-2,1^{j-1},2\) | \(b^j L^{-1} b L b^{1-j}\) |
| First row, positive extra | \(1,(-1)^j,2,1^{j-2},2\) | \(b^j L^{-1} b^{-1} L b^{1-j}\) |

In the list column exponents mean repetitions, with zero
repetitions omitted. To check the table, use \(KL=\Delta b^{-1}\),
\(L^{-1}K=b\), \(LK=\Delta L b^{-1} L^{-1}\), and
\(\Delta^{-1}L=b^{-1}L^{-1}b^{-1}\).
In the first and third entries of the table one inverse \(\Delta\)
remains after collecting unit runs. Combine it with the first
\(L\) of the \(L^3\) or \(L^2\), respectively.
In the middle entry there is no remaining \(\Delta\).
Equation (1) determines \(e\) in each case.

Finally cycle the last \(L^{-1}\) to the front of \(aX\).
The prefix is now \(L^{-1}a b^{-1}L=b c^{-1}b^{-1}a\).
Cancel the first \(b\) against the last \(b^{-1}\) by cycling.
Cycling the remaining last \(L\) across \(c^{-1}\) gives
\(a b^{-1} a Y\). This has at most two occurrences of \(c\),
so [end-generator detection](four-strand-two-crossings.md)
proves triviality. This concludes the mixed case.
