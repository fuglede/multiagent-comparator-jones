# A single outside crossing and internal powers of both signs

Here we prove detection for (1) of the
[centralizer theorem](four-strand-centralizer.md) when
\(h=1,k=0\) and the internal powers \(n_i\) include both signs.
All arguments are on paper. Use \(a,b,c,L,K,X,\Delta,r,e\) and
the sum variables of that theorem. In particular
\[
  \beta=aX,\quad w=2S+3R+1,\quad
  \alpha=(1+y)/2,\quad N=S+R,\qquad
  T=M_{22}+\alpha(M_{11}+y^N).
\]
Here \(r\) is even. By (8) the high degree of \(T\) is \(R+P+1\).

If all degrees of \(T\) lie in
\(I_w=[(w-3)/2,(w+3)/2]\), then \(R\ge2Q-2\). The writhe
bound gives \(P+2Q\le4\). Since the list length is odd and
both signs occur, the only possibility is two \(+1\)'s and
one \(-1\), with \(R=0,e=-2\). Up to reversal this gives
\(X=b^{-2}L b^2\) or \(X=b^{-1}L b^2 L b^{-1}L^{-1}\).
Apply the [single-power cancellations](four-strand-centralizer-single.md)
and the two-occurrence theorem.

Otherwise the extremes of \(T\) have equal coefficients and
sum to \(w\) by the [range argument](four-strand-centralizer-balanced.md).
Also \(U\) has span two more than \(T\), with the same extreme
coefficients. The latter have magnitude one. Indeed in the
[folded normal form](four-strand-folded-signature.md#the-signature-fixes-the-center-up-to-two-choices)
an alternating word has unique extreme paths in the two triangular
matrices, a parabolic has two monomials up to a common scalar,
and an elliptic at odd writhe has trace zero.

Thus (8) forces a **single negative run**. If it is at an end,
the extreme calculation (5) remains valid. The exponent 1 at the
seam now costs one degree to change but can save a degree only if
both neighbors are positive. More explicitly the change in the
number of switches is at most two per flipped position, and all
other powers cost at least two each, so even a tie requires flipping
just this 1. Hence \(D=2A+3-r\). The low degree of \(T\) is \(R-Q\)
since at this degree \(M_{22}\) and \(M_{11}/2\) have coefficients
of opposite signs and magnitudes two and one. The term from
\(y^N\) starts later. Equating the high degree with \((w+D-2)/2\)
and the span with \(D-2\) gives \(e=-P,\ A=r\). This is exactly
the one-extra-unit case of the
[mixed-list reduction](four-strand-centralizer-single.md#mixed-internal-list),
which does not use \(p\ge2\) in its braid moves.

## Both ends positive

The runs are now positive, negative, positive of lengths \(l,j,k\),
respectively. Write \(\lambda=(-1)^{e+l+k+1}\) and \(E=A-r+1\).
The high coefficient of \(T\) is \(\lambda\). At the low end
\(M_{22}\) and \(M_{11}/2\) cancel at degree \(R-Q\).
Writing the first surviving degree as \(R-Q+J\), the sum of
degrees condition and the writhe give
\[
         J=N\ge1,\qquad S=3N+1-w,\qquad P\ge3N-1>N .                 \tag{1}
\]
The low coefficient of \(M_{22}\) is \(2\lambda\).

Here is a rational recursion to measure this cancellation.
In (3) write \(K_1/y=\left(\begin{smallmatrix}s&g\\h&-s\end{smallmatrix}\right)\)
so \(s=(1+y)/(1-y)\). In this calculation put
\[
 C=1+1/s^2=2(1+y^2)/(1+y)^2,\quad
 t_0=1/(\alpha C)=(1+y)/(1+y^2),\quad
 f_n(t)=\frac{1-y^nt}{1-Cy^nt}.
\]
Define \(t_L=f_{n_1}(\cdots f_{n_{r-1}}(1))\), and \(t_R\)
by the reversed list. In fact
\[
 t_L=-\frac{s M_{12}}{g M_{22}},\qquad
 t_R=-\frac{s M_{21}}{h M_{22}},\qquad
 \frac{M_{11}}{M_{22}}=-C t_Lt_R+O(y^A).                           \tag{2}
\]
The first formula follows by adding \(K L^n\) on the left,
and the second by the transposed calculation. The last uses
\(\det M=y^{S+2R}\), whose order relative to \(M_{22}^2\) is \(A\).
All series here are at zero. Thus
\[
                 1-t_Lt_R/t_0=\tfrac12 y^N+O(y^{N+1})              \tag{3}
\]
by (1) and the ratio of the two low coefficients. The monomial
in \(T\) starts \(P>N\) places after \(R-Q\).

Each input to a step is a unit with constant term 1 after
a positive power or \(1/2\) after a negative power. Useful
facts from the recursion are
\[
 f_1(t_0)=t_0,\qquad f_{-1}(\alpha)=\alpha,\qquad
 f_n(t)-f_n(u)=\frac{(C-1)y^n(t-u)}
                       {(1-Cy^nt)(1-Cy^nu)}.                       \tag{4}
\]
Thus differences gain \(|n|\) orders. For \(n>0\) the leading
coefficient is unchanged. For \(n<0\) divide it by four times
the product of the two input constants.

If both ends have powers at least two, the left side in (3)
begins with \(y\), impossible. If both are 1, each end contributes
\(1\) or \(1/2\) to the linear coefficient of \(t_Lt_R\).
This gives a nonpositive coefficient in (3). Equality to zero
requires \(l=k=1\), but then \(P=2,\ S\le1\) contradict (1)
with \(N\ge2\). By reversal take the initial run of ones to
have length \(i\ge1\) and the last power \(B\ge2\). Define
\[
 u=\begin{cases}i&i=l,\\i+1&i<l.\end{cases}
\]
By (4), \(t_L/t_0-1\) starts at order \(u\) with coefficient
\(-1/2\) if \(i=l\), otherwise \(-1\). Indeed the first input
after the ones is a negative step or a positive step of size
at least two. Also \(t_R-1\) starts at order \(B\), with
coefficient \(1/2\) for \(k=1\) and 1 otherwise. Hence \(B\ge u\).

## The same initial run in the fold

In the fold, conjugate \(K=a^2 b\) to \(H=aba\) by \(a\),
leaving all diagonal powers alone. Now the cyclic list of
exponents between \(H\)'s is \(2n_1,\ldots,2n_{r-1},1\).
Use \(H a H=Z a^{-1}H a^{-1}\), \(Z=H^2\).
A consecutive triple \(d,1,d'\) is replaced by \(d-1,d'-1\)
and a central \(Z\). Make this change \(u\) times going into
the initial string of twos. The last power \(2B\) becomes
\(2B-u\ge2\). If \(i=l\), there is a remaining 1 next to a
negative power, with no possible tie in the degree computation.
If \(i<l\), the first power after the twos becomes
\(2n_{i+1}-1\ge3\). All other powers have magnitude at least two.

The resulting list has two sign changes. Each step removed one
\(H\) and decreased the absolute exponent sum by three.
Applying the proof of (5) to this final list gives
\[
           \operatorname{span} U=2A+3-r-2u,\qquad E=1+2u-N .        \tag{5}
\]
The second equation uses \(\operatorname{span} T=A+1-N\).

If \(i=l\), equality \(B=u\) could work in (3) only for \(k=1\)
and \(N>u\). But then \(S\le 2u-1\), contrary to (1). Thus
\(B>u,\ N=u\).
If \(i<l\), (3) forces \(B=u\), with \(N=u\) for \(k=1\).
For \(k>1\) we have \(N>u\), and \(E\ge u\) from the last
and first nonunit powers. Hence \(N=u+1,\ E=u\) by (5).
This gives just three cases:
\[
\begin{array}{c|c|c|c}
       &B&N&E\\\hline
  i=l& i+1\text{ or }i+2 & i&i+1\\
  i<l,\ k=1&i+1&i+1&i+2\\
  i<l,\ k>1&i+1&i+2&i+1 .
\end{array}                                                       \tag{6}
\]
The remaining [coefficient comparison](four-strand-centralizer-defects.md)
finishes all three cases.
