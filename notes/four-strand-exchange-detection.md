# Jones detection for every four-braid admitting an exchange move

**Theorem (paper proof with a small integer certificate).** Let \(a,b,c\)
be the standard positive generators of the four-strand braid group.
Suppose a braid is conjugate to
\[
                          g c h c^{-1},\qquad g,h\in\langle a,b\rangle .
\]
If its closure is a knot with Jones polynomial one, the knot is trivial.
This also covers the other exchange sign by cyclic permutation.
The [two-crossing theorem](four-strand-two-crossings.md) includes
two crossings of equal sign using a separate trace argument.

The proof uses the [two-tangle equation and integer obstruction](four-strand-exchange.md).
The extreme degrees force the central powers of the two three-braids
to lie in two configurations. The next **two coefficients** at each
end then control the numbers of alternating blocks. We use the integer
obstruction a second time to control their lengths.

Besides the easy case with a unit lower left entry, only one family
survives. Up to mirror and swapping the pieces, its writhe is one.
Put \(B=b^{-1}\). Ignoring powers of \(a\) at either end of each piece,
\(g\) and the **mirror of \(h\)** have the forms
\[
                  B^n a B,\qquad B^{n+1} a B,\qquad n\ge1,              \tag{7}
\]
respectively. Either word can independently be read backwards.
Here and below mirroring inverts each letter without reversing the order.

## Representatives and the two ends of the polynomial

Retain \(y,d,r,p,D_g,w\) from the [first note](four-strand-exchange.md).
We may assume \(w=1,3,5\). For each piece put \(q=|M_{21}(1)|\).
The case \(q=1\) is already proved, so assume \(q\ge3\) for each piece.
After deleting powers of \(a\) on the left and right, write
\[
             g=Z^m W,\qquad W=B^{i_0}a^{v_1}B^{i_1}\cdots a^{v_k}B^{i_k}
\]
with positive run lengths, allowing just \(B^{i_0}\). Indeed, for each
\(0<u<q\) coprime to \(q\), use the odd-length positive simple continued
fraction for \(q/u\), splitting the last term if needed. Its runs give
the first column \((u,q)^t\) by successive shears. The choice of sign
and center and the two outside powers are justified by the integral
lifting argument in the first note. Use
\[
 A_0=\sum v_j,\quad B_0=\sum i_j,\quad N=A_0+B_0,\quad
 \epsilon=(-1)^m,\quad l=3m-B_0,\quad u=3m+A_0 .
\]
From now on \(u\) denotes the upper degree. We have \(B_0\ge2\),
\(N\ge3\), \(\lambda=-\epsilon q\), and the representative writhe
\(e_g=l+u\). Deleting outside powers preserves \(D_g\) and \(\eta_g\).
We always use the **original** \(w\) in the two-piece equation.

For \(k\ge1\) let \(z\) count the end runs of \(B\) of length one
and set \(z=0\) for \(k=0\). The extremes of \(D_g\) are \(l,u\),
both with coefficient \(\epsilon\). Write \(H_j,E_j\) for the
coefficients \(j\) steps from the high and low ends, divided by
\(\epsilon\). Then
\[
 \begin{split}
 H_1&=k+1-z,\qquad E_1=k,\\
 H_2-E_2&\le k\qquad(z=0).                                           \tag{8}
 \end{split}
\]
For \(W=B^i a^v B^j\) we also use
\[
 E_2=[v\ge2]+[i\ge2]+[j\ge2],\qquad
 H_2=1+[i\ge3]\quad(i\ge2,\ j=1).                                    \tag{9}
\]
Brackets here are truth values in \(\{0,1\}\). Reversing \(W\) preserves
all these coefficients.

Here are details of the coefficient calculation. Removing the center
leaves \(D_W\) multiplied by \(\epsilon y^{3m}\). Put
\(P=x^{A_0}M_W(1/x)\), \(U=P_{11}\), \(C=P_{21}\), and
\(s_i=1+x+\cdots+x^{i-1}\). The factors of \(P\) are
\[
 B^i:\begin{pmatrix}1&0\\s_i&x^i\end{pmatrix},
 \qquad a^v:\begin{pmatrix}1&x s_v\\0&x^v\end{pmatrix}.
\]
The two lists of coefficients in ascending order in \(x\) come from
\[
 x^{A_0}D_W(1/x)=C+(1-1/x)P_{22},\qquad
 x^{B_0}D_W(x)=x C+(1-x)U.                                           \tag{10}
\]
For the second identity first reverse the word. Reversal preserves
\(D_W\) since the two generators are self-adjoint for the symmetric
bilinear form with rows \((-yd,y),(y,d)\), and \(D_W\) is the pairing
of \((1,d)^t\) with its image divided by \(y+d^2\).
The matrix of the reversal at \(x\), multiplied by \(x^{B_0}\),
is then \(\left(\begin{smallmatrix}P_{22}&P_{12}/x\\x C&U\end{smallmatrix}\right)\)
by transposing the factors and conjugating by
\(\left(\begin{smallmatrix}0&1\\x&0\end{smallmatrix}\right)\).

For \(k=0\) use \(C=s_N,U=1,P_{22}=x^N\) directly. Otherwise
\(U=1+kx+O(x^2)\), since prepending each \(a^v\) adds one to the
linear coefficient of the first component and each intervening
\(B^i\) restores constant term one in the second. With \(i=i_0,j=i_k\)
we have
\[
        C=s_i U+O(x^{i+1}),\qquad P_{22}=x^{j+1}(1+O(x)).
\]
The first follows from the factor \(a^{v_1}\) and the second from
the last \(a^{v_k}B^j\). This proves the extremes and the linear terms.
When \(i,j\ge2\), subtracting the two parts of (10) gives
\[
       (1-x)(C-U-P_{22}/x)=x+(k-[i=2]-[j=2])x^2+O(x^3).
\]
For \(k=1\), insert \(U=1+x s_v s_j,\ C=s_i U+x^{i+v}s_j\) and
\(P_{22}=x^j(s_i x s_v+x^{i+v})\) to obtain (9).

We also need two elementary estimates at \(y=1\). If the diagonal
entries of \(M_W(1)\) are \(a_0,d_0\), put
\[
                  T_g=(a_0+d_0-2\epsilon)/q .
\]
Then \(0\le T_g\le2\). Both diagonal entries lie between 1 and \(q-1\),
as seen by removing the first and last \(B\) runs respectively.
For \(\epsilon=1,\ k\ge1\), in fact
\(T_g<1/i_0+1/i_k\) since \(q\ge i_0 a_0,i_k d_0\).
For \(k\ge1\) we have
\[
  q\ \ge\ B_0+A_0(B_0-1)
     =2N-3+(A_0-1)(B_0-3).                                            \tag{11}
\]
Expand the positive shear product by choosing the off-diagonal parts
of the \(a\) runs. The constant term is \(B_0\), and choosing one run
gives \(v_j\) times the product of the two positive sums of \(B\)
lengths on its sides. Each product is at least \(B_0-1\).
For \(k=2\) there is additionally \(v_1v_2 i_0 i_1 i_2\).

## Small inputs

If \(N\le5\) then \(q\le8\). Starting at \((1,0)^t\), after \(n\)
single shears the sorted entries are bounded by consecutive Fibonacci
numbers \(F_{n+2},F_{n+1}\) with \(F_1=F_2=1\). Thus the smaller
absolute entry is one of \(3,5,7\), since it is odd. The
[certificate](../scripts/four-strand-exchange.py) takes these three
values. It uses no cutoff on the other piece.

For reproducibility, for each sign and \(w\) take each signed divisor
\(\eta_g\) of \(\Phi_w(\lambda)\) and recover \(\mu\) by (1). Discard
even partners, those of smaller absolute value, and noncoprime pairs.
Apply (1) in reverse to get \(\eta_h\). For each unit residue use the
continued fraction above. The integer equation
\[
  \eta_g=(A_0-B_0+6m)\lambda+\epsilon(a_0+d_0)-2-\lambda^2,
  \qquad \epsilon=-\lambda/q
\]
fixes \(m\), which must have the right parity. Do the same for \(h\).
This leaves **21 pairs** before using the Laurent equation. Put
\(J_g=rd-D_g\). Equation (3) of the first note is
\[
 p y^{w+2}\overline{D_g}\,\overline{D_h}
        =J_gJ_h+p d\,(-y)^{(1-w)/2}.                                  \tag{12}
\]
Testing just \(y=2\) by exact fractions leaves the following pairs,
up to reversing either run list. Run lists are shown with their
central exponent.
\[
\begin{array}{c|c|c|c|c}
 q&w&(\lambda,\mu)&(W_g,m_g)&(W_h,m_h)\\\hline
 3&1&(-3,5)&((1,1,1),0)&((2,1,1),1)\\
 5&1&(-5,7)&((2,1,1),0)&((2,2,1),1)\\
 7&1&(-7,9)&((3,1,1),0)&((2,3,1),1)
\end{array}
\]
These all give (7). Indeed the mirror of \(Z B^2 a^n B\), multiplied
by \(a\) at both ends, is \(B a B^{n+1}\). The matrices at one agree
by multiplication and the exponent sums agree, which suffices by the
projective quotient. Run the entire table with
`python3 scripts/four-strand-exchange.py`.

## Matching degrees for the remaining inputs

Assume henceforth \(N,M\ge6\), writing \(M\) for the length of the
other alternating representative. For any one piece set
\[
            s=\max\deg J_g-u,\qquad t=l-\min\deg J_g .
\]
In this section \(t\) denotes a degree difference. Since
\(rd=-y^2+y-1+y^{-1}\), we have the following table. Normalize the
leading coefficient of \(J_g\) by dividing by \(-\epsilon\).
\[
\begin{array}{c|c|c}
  & s &\text{normalized leading coefficient}\\\hline
 u>2 &0&1\\
 u=2,\ \epsilon=1 &0&2\\
 u=2,\ \epsilon=-1 &-1&1+H_1\\
 u<2 &2-u&\epsilon
\end{array}
\]
For \(t\) and the lowest coefficient use the same table with
\(u,\epsilon,H_1\) replaced by \(1-l,-\epsilon,E_1\). Indeed for the
mirror \(D^\#=-y\bar D\), \(J^\#=-y\bar J\), by the two generator
matrices or by conjugating their reciprocals by
\(\operatorname{diag}(1,-y)\). Thus mirroring interchanges \(s,t\)
and preserves \(N\). At most one of \(s,t\) is nonzero for each piece.

Use \(\Sigma\) to sum over the two pieces. The last term of (12) has
degrees from \(b_0=-(w+1)/2\) to \(b_0+3\). Each \(J\) has highest
degree at least one and lowest degree at most zero. If both highest
degrees were one, both \(u\)'s would be two, hence both \(l\)'s at
most \(-4\), and the left side would have degree \(w+3-\Sigma l>2\).
Consequently the highest degrees must agree above the last term,
giving
\[
                 \Sigma(l+u)=w+3-\Sigma s.                             \tag{13}
\]
The lowest degrees also agree strictly below the last term. Otherwise
both minima must be at least \(b_0\). Then each \(l\ge b_0\ge-3\)
and each \(u\ge3\), so \(\Sigma s=0\). The left side has minimum
\(w+1-\Sigma u\ge b_0\), hence
\[
        N+M=2\Sigma u-\Sigma(l+u)\le 2w\le10,
\]
which is impossible. The lower equality thus gives
\[
       \Sigma(l+u)=w+1+\Sigma t,\qquad \Sigma(s+t)=2.                   \tag{14}
\]
At either end the two normalized coefficients in the table must
multiply to one by (12).

No entry with \(u=2\) can occur. A coefficient two is excluded.
In the cancellation case the coefficient of \(y\) in \(J_g\)
is \(1+H_1\), so \(H_1=0\). By (8) the word is \(B a^v B\)
before the center. At one both unsigned diagonal entries are
\(v+1=q-1\), and the central sign is negative. Thus
\(\tau_g-2=-2q\) and \(q\mid\eta_g\), impossible by (1)
since \(\Phi_w(\lambda)\equiv\pm1\bmod q\).
The case \(l=-1\) follows by the same calculation on the mirror,
since mirroring preserves \(\eta_g\) and \(q\).

All differences are now nonnegative. They cannot both be ones at
the same end. Two upper ones would give both \(u=1\) and contradict
(14), and two lower ones would give both \(l=0\) and contradict (13).
This leaves the following alternatives up to permutation.

* One \(s=2\) and the other piece has neither correction, or the
  reflected configuration with one \(t=2\).
* One piece has \(s=1\) and the other has \(t=1\).

## A correction of two at one end is impossible

Mirror the entire braid if needed, allowing \(w\) of either sign in
this paragraph, to take \(s_g=2\). The extreme coefficients give
\(u_g=0,\ \epsilon_g=1\). In particular \(A_0\) is a multiple of six.
If \(A_0=0\) then \(g=B^N\) up to outside powers and \(\eta_g=0\),
impossible by (1) at the original positive writhe. Here vanishing of
\(\eta\) is mirror invariant since both \(e\) and \(\lambda\) change
sign and the integral trace is unchanged. Hence \(A_0\ge6,\ N\ge8\).

Now \(l_h\le-2,\ u_h+l_h=N+w+1\) by (13), so \(u_h\ge N+w+3\ge6\).
The highest degree \(2+u_h\) in (12) exceeds the top of the last term
by at least four. Compare the first three coefficients in descending
order, dividing by the common leading coefficient. On the left the
lists to multiply are
\[
           (1,-1,1),\quad (1,k_g,E_{2,g}),\quad (1,k_h,E_{2,h}).
\]
On the right they are
\[
                         (1,-1,2),\quad(1,k_h+1-z_h,H_{2,h}).
\]
The linear equation gives \(k_g+z_h=1\), hence \(k_g=1,z_h=0\).
The quadratic equation now gives
\[
              H_{2,h}-E_{2,h}=k_h+E_{2,g}-1 .
\]
By (8) and (9) this forces \(W_g=B a^{A_0} B\). Thus
\(q_g=A_0+2\ge8\) and \(T_g=2-4/q_g\).

But the omitted outside powers of \(a\) sum to \(-1\) by (13).
Each such power \(a^j\) increases the integral trace by
\(j\epsilon q\), while the representative trace minus two is
\(\epsilon q T\). Equation (4) therefore gives
\[
                   |T_g+T_h-1|=1/(q_g q_h).
\]
This contradicts \(T_g\ge3/2,\ T_h\ge0\).

## A correction of one at each end

Take \(s_g=t_h=1\) with \(w>0\). By the table \(u_g=1,\epsilon_g=1\)
and \(l_h=0,\epsilon_h=-1\). Use \(f\) for the mirror of \(h\) and
normalize its outside powers as before. Both \(g,f\) now have
\(u=1,\epsilon=1\), and their lengths are \(N,M\) respectively.
In particular \(A_0\equiv1\bmod 6\) for each, so \(k\ge1\).
Equation (13) gives
\[
                M=N+w,\qquad \lambda=-q_g,\quad \mu=q_f .
\]
In (12) the two common extremes are \(2+M,-N\), each separated
by at least three degrees from the last term. Substituting
\(D_h=-y\bar D_f,\ J_h=-y\bar J_f\) and dividing by \(-y\) thus
permits comparison of the first three coefficients at either end of
\[
                  p y^w\bar D_g D_f\quad\text{and}\quad J_g\bar J_f .
\]
At the high end the left lists are
\((1,-1,1),(1,k_g,E_{2,g}),(1,H_{1,f},H_{2,f})\).
The right lists are \((1,0,1+H_{1,g}),(1,k_f,E_{2,f})\), after
absorbing the two minus signs. At the low end interchange \(g,f\).
The linear equations give
\[
                            k_g=z_f,\qquad k_f=z_g.                     \tag{15}
\]
In particular each \(k\) is one or two.

They must be equal. Indeed the piece with \(k=1,z=2\) would have
\(W=B a^{A_0}B\) with \(A_0\ge7\), hence \(q=A_0+2\ge9\) and
\(T=2-4/q\). The piece with \(k=2,z=1\) has \(T<3/2\) by the
end-run bound. Yet the normalized representatives for \(g\) and
the mirror of \(f\) have total writhe \((2-N)-(2-M)=w\).
Equation (4), with outside powers summing to zero, gives
\[
                           |T_g-T_f|=1/(q_g q_f).
\]
This is impossible since \(q\ge9\) on the first piece and the
other absolute entry is at least three.

Now \(H_{1,g}=H_{1,f}=1\). The quadratic comparisons give
\[
       E_{2,g}+H_{2,f}=2+E_{2,f},\qquad
       E_{2,f}+H_{2,g}=2+E_{2,g},\qquad H_{2,g}+H_{2,f}=4.             \tag{16}
\]
If both \(k=1\), then up to reversal each \(W=B^i a^v B\)
with \(i\ge2,\ v\equiv1\bmod 6\). Equations (9) and (16) give
\(i\ge3\) for each. Either both \(v=1\) or both \(v\ge7\).
Indeed \(T=v(i+1)/((v+1)i+1)\) is at most \(4/7\) in the former
range and greater than \(7/8\) in the latter. Mixed choices would
again violate the bound on \(|T_g-T_f|\).

Except when both \(v=1\) in this last case, we have
\[
                          q_g\ge2N+3,\qquad q_f\ge2M+3.                \tag{17}
\]
For \(k=1,\ v\ge7,\ i\ge3\) use (11). For \(k=2\), we have
\(A_0\ge7,\ B_0\ge3\), and the additional term in (11) is at least
\(v_1v_2\ge A_0-1\ge6\).

To exclude (17) put \(q=q_g,\ Q=q_f\). Substituting
\(\eta_g=-q(q-N+2-T_g)\) in (1), write
\[
         -\Phi_w(-q)=q^3+wq^2+bq+c,\quad
         (b,c)=(-1,-1),(3,1),(-5,-1)
\]
for the three writhes in order. Rearrangement gives
\[
 qQ=(M-2+T_g)q+(N-2+T_g)Q+b+c/q
      \ \le\ Mq+NQ+4 .
\]
By (17) this is at most \(qQ-3(q+Q)/2+4<qQ\), a contradiction.

We are left with both \(v=1\). Now \(q=2N-3,\ Q=q+2w\) and
\(\eta_g=-(q^2-1)/2\). Equation (1) becomes
\[
                  q^3+wq^2+bq+c=(q+w)(q^2-1).
\]
Only \(w=1\) is possible. This proves (7) for all remaining lengths.

## Closing the surviving tangles

The partial closure of \(B^n a B\) is a rational tangle. To see the
two boundary twists explicitly, draw the three boxes from top to
bottom with position three on the right. The two right ends of the
\(n\)-twist box go to the two right ends of the bottom single crossing.
One arc is straight down position three past the middle crossing and
the other is the outside closure arc. These two arcs bound an empty
bigon between the boxes on their right. Thus the bottom crossing
adds a single boundary half twist to the \(n\)-twist box, up to a
turn of the disk. The two remaining inward ends on the left now go
to the middle single crossing, another boundary half twist. Reversing
the order, mirroring, and adding powers of \(a\) at either end all
preserve rationality.

Hence the original closure glues two rational tangles. It is covered
by [detection for a chain of rational tangles](jones-tangle-tree.md),
or just by rational knot classification since its determinant is one.
This proves the theorem. The topological conclusion uses ordinary
isotopy of braid closures and hence Markov's theorem for the challenge
formulation.
