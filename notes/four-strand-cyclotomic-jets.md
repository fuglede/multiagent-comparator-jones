# Finite root-of-unity data fail even for hyperbolic four-braid knots

**Theorem (paper proof).** Fix a positive even integer \(M\), an order
\(r\ge1\) and a sign. There are hyperbolic knots of arbitrarily large
genus, of braid index exactly four, with
\[
           (t^M-1)^r\mid V_K(t)-1,\qquad
           [ (t+1)^r ] (V_K(t)-1)\ne0
\]
where the displayed Taylor coefficient at minus one has the prescribed
sign. The representing four-braids have writhe three. Under folding
\(\sigma_3\mapsto\sigma_1\) their image is *exactly* the three-strand
half twist \(\Delta_3\).

In particular no fixed finite selection of derivatives at roots of unity
detects the unknot, even on prime four-braid knots. Take \(M\) divisible
by two and the orders of the selected roots and take \(r\) larger than
all selected derivative orders. The nonzero coefficient rules out
accidental equality of Laurent polynomials. This strengthens the
[connected-sum construction](jones-vanishing-jets.md) for this question.
That construction also gives a group statement for arbitrary jets.
For exact equality with the same folded braid, see the
[fourth-power criterion](four-strand-half-twist-fold.md).
The [finite-test criterion](four-strand-finite-tests.md) covers
arbitrary sets of reciprocal pairs and gives a quadratic length
bound for simultaneous examples including 2 and its reciprocal.

First we give explicit words with the polynomial properties. We then
use a normal subgroup to obtain the geometric properties. The latter
step is existential.

## An explicit commutator

In \(B_4\) set
\[
 d=\sigma_1\sigma_2\sigma_3,\quad
 A=(\sigma_1\sigma_2)^{6L},\quad B=\sigma_3^M,
 \qquad L>0,\quad M\mid 6L .
\]
Here \(A\) denotes a braid. Use \([g,h]=ghg^{-1}h^{-1}\). Put
\[
 U_0=A,\qquad U_{j+1}=[B,U_j],\qquad
 C_1=U_2,\qquad C_r=[A,U_{r-1}]\quad(r\ge2).
\]
Each \(C_r\) is pure, has writhe zero, and folds to the identity
since \(A\) folds to a central braid. Thus \(d C_r^\epsilon\)
for \(\epsilon=\pm1\) closes to a knot and folds to \(\Delta_3\).
For these words the coefficient in the theorem is
\[
 \epsilon\begin{cases}
 24LM^2 & r=1,\\
 72L^2M^{r-1} & r\ge2\text{ even},\\
 -216L^2M^{r-1} & r\ge3\text{ odd}.
 \end{cases}                                                \tag{1}
\]

Use the three-dimensional Burau block \(\rho\) of
[FourStrandTrace](../Proofs/FourStrandTrace.lean).
Write \(x=1+t,\ u=1+t+t^2,\ D=\rho(d)\).
For any pure \(C\) in the kernel of folding, the
[four-strand Jones trace formula](four-strand-trace-formula.md)
at \(dC\) minus the same formula at the unknot \(d\) yields
\[
         V_{\widehat{dC}}-1=\frac{tu}{x}
                          \operatorname{tr}(D(\rho(C)-I)).     \tag{2}
\]
Indeed the writhe is fixed by folding and the entire folded term
cancels. We work over the Laurent field and use orders of vanishing
entrywise. Keep track of the pole at \(x=0\).

## The local two-dimensional calculation

Take the ordered basis
\[
     \xi=(1,x,0)^t,\qquad w=(1,x,u)^t,\qquad e=(1,0,0)^t .
\]
Its determinant is \(xu\). Both \(A,B\) preserve the first plane
and the last line. Direct generator multiplication gives their plane
matrices
\[
 A_*=\begin{pmatrix}t^{6L}&0\\0&1\end{pmatrix},\qquad
 B_*=I+\frac{x f_M}{u}\begin{pmatrix}-t&1+t^2\\t&-1-t^2\end{pmatrix},
 \qquad f_M=\frac{1-t^M}{1+t}.
\]
On \(e\) they act by \(t^{6L}\) and 1. In fact
\((\sigma_1\sigma_2)^3\) has matrix \(\operatorname{diag}(t^3,1,t^3)\)
in this basis. The formula for \(B\) follows from
\((\rho(\sigma_3)-I)^2=-x(\rho(\sigma_3)-I)\).

All commutators of these two matrices act trivially on the last line.
For such a commutator \(C\) write
\(Z=C_*-I=(z_{ij})\). The first square block of \(xu D\) in this
basis is
\[
            \begin{pmatrix}
              -t^2&-xt^2(1+t^2)\\
              tx^2&-t^3 x
            \end{pmatrix}.
\]
For example \(D(v_1,v_2,v_3)=t(-v_3,v_1-v_3,v_2-v_3)\) in the
original coordinates. Consequently (2) reads
\[
 x^2(V_{\widehat{dC}}-1)=
 t\big(-t^2z_{11}-xt^2(1+t^2)z_{21}
          +tx^2z_{12}-t^3x z_{22}\big).                      \tag{3}
\]

Near \(x=0\), write \(a=-6L\). Since \(f_M(-1)=M\),
\[
 A_*=I+xaE+O(x^2),\quad B_*=I+xMF+O(x^2),\qquad
 E=\begin{pmatrix}1&0\\0&0\end{pmatrix},\
 F=\begin{pmatrix}1&2\\-1&-2\end{pmatrix}.
\]
For \(P=I+x^i P_0+\cdots,\ Q=I+x^j Q_0+\cdots\) with \(i,j>0\),
\[
 [P,Q]-I=(PQ-QP)P^{-1}Q^{-1}
 =x^{i+j}(P_0Q_0-Q_0P_0)+O(x^{i+j+1}).                       \tag{4}
\]
Thus
\[
 (U_k)_*-I=x^{k+1}aM^k P_k+O(x^{k+2}),\qquad
 P_k=\begin{cases}
 \begin{pmatrix}0&-2\\-1&0\end{pmatrix}& k\text{ odd},\\[3pt]
 \begin{pmatrix}-4&-6\\3&4\end{pmatrix}& k>0\text{ even}.
 \end{cases}
\]
Indeed starting at \(P_0=E\), the map \(P\mapsto FP-PF\) alternates
between these two matrices after the first step.

For \(r=1\) the \(z_{11}\) term of \(U_2-I\) starts with
\(-4aM^2 x^3\). All other terms on the right of (3) have order at
least four, giving the first line of (1). For \(r\ge2\), put \(k=r-1\).
Then
\[
 Z=x^{r+1}a^2M^k(EP_k-P_k E)+O(x^{r+2}).
\]
The two diagonal entries are actually \(O(x^{2r+1})\).
To see this use the exact identity
\[
 Z=(A_*(U_k)_* A_*^{-1}-(U_k)_*) (U_k)_*^{-1}.
\]
The first factor has zero diagonal and order at least \(r+1\).
The second is \(I+O(x^r)\). In particular the diagonal terms do
not contribute to degree \(r+2\) of (3), even at \(r=2\). The only
contribution comes from \(z_{21}\), multiplied to leading order by
\(2x\). Since \((EP_k-P_k E)_{21}=-(P_k)_{21}\), we obtain (1).
Replacing \(C_r\) by its inverse negates these leading terms, with
the quadratic remainder too deep to contribute.

## All other roots simultaneously

At a root \(\zeta^M=1\) with \(x u\ne0\), both \(A_*,B_*\) are
identity at the root. Equation (4) with local parameter \(t-\zeta\)
gives order at least \(r+1\) for \(C_r-I\) there. In the case
\(r=1\) it gives at least three. Neither the basis nor (2) is singular.

At primitive cube roots, where \(u=0\), use the original basis.
Here \(\rho(B)=I+f_M(\rho(\sigma_3)-I)\) still equals the identity
at the root. We need no such property of \(A\). The first commutator
\(U_1\) has order at least one relative to identity. Repeated use
of (4) gives order at least \(j\) for \(U_j-I\). Commuting with
the invertible regular matrix \(\rho(A)\) preserves at least this
order. Hence \(C_r-I\) has order at least \(r-1\) in the original
basis, and the factor \(u\) in (2) supplies the remaining order.
All these estimates hold for inverses. Together with (1) this
proves the Laurent divisibility, since the roots are simple and
\(t^M-1\) is monic.

## Passing to hyperbolic knots of unbounded genus

Let \(H\) be the intersection of the pure braid group, the kernel of
folding, and the kernel of the original three-dimensional representation
modulo \((t^M-1)^{r+2}\). These are normal subgroups. The intersection
is nontrivial since it contains \(C_{r+3}\). Indeed at minus one
the plane calculation gives order \(r+4\) before changing back, and
the basis inverse loses at most one. At the other roots the bounds
above give at least \(r+2\) already in the original basis.
Nonidentity follows from the nonzero coefficient (1). Also \(H\)
meets the center trivially by writhe.

For \(b=d C_r^\epsilon\) and any \(h\in H\), the knot closure of
\(bh\) still has the same fold and permutation. By (2) the Jones
difference between \(bh\) and \(b\) vanishes to order at least
\(r+1\) at every \(M\)-th root, preserving even the coefficient (1).

We use [Ito, Theorems 2 and 3](https://arxiv.org/pdf/1402.2028#page=2).
By unboundedness and left invariance of the Dehornoy order, choose
\(h\in H\) above \(b^{-1}\Delta_4^{2N}\) for arbitrarily large \(N\).
Then \(bh>\Delta_4^{2N}\). Ito's genus and braid index bounds apply.
Here the pseudo-Anosov condition for his hyperbolicity bound follows
directly from the fold and the nonzero Jones coefficient, as follows.

* A periodic four-braid with a four-cycle and writhe three is conjugate
  to \(d\), by the periodic classification. This would give Jones one.
* A nonperiodic reducible braid with transitive permutation exchanges
  two two-puncture disks. As in the
  [regular form calculation](four-strand-unitary-obstruction.md#detection-for-periodic-and-reducible-four-braids)
  using [González-Meneses and Wiest, Lemma 3.1 and §5.1](https://www.numdam.org/article/ASENS_2004_4_37_5_729_0.pdf),
  it is conjugate to
  \((\sigma_2\sigma_1\sigma_3\sigma_2)^p\sigma_1^q\).
  Its fold is conjugate to \(Z^p\sigma_1^{q-2p}\) with
  \(Z=(\sigma_1\sigma_2)^3\). At \(t=-1\) this has two-dimensional
  trace \(\pm2\). The fold \(\Delta_3\) has trace zero.

Thus \(bh\) is pseudo-Anosov. For \(N>2\) Ito's Theorem 2(3) now
gives hyperbolicity. This proves the claimed existence without
requiring an unknot hypothesis for an arbitrary starting coset.

## Checks and limits

[FourStrandCyclotomicJets](../Proofs/FourStrandCyclotomicJets.lean)
checks the two invariant blocks and the cleared rotation formula,
the difference in (4), the Lie recurrence at every positive index,
and the factor isolating \(2z_{21}\) in (3). Orders of series,
the group argument and the geometric step are paper proofs.
[The exact script](../scripts/four-strand-cyclotomic-jets.py)
multiplies the original three- and two-dimensional Laurent matrices
on explicit words for \(r=1,\ldots,5\) and both signs. It checks
divisibility and the exact coefficient without the change of basis.

At fixed \(M,r\) these examples survive the indicated tests and fail
the next one at minus one. The construction gives no single knot
with unit Jones.
