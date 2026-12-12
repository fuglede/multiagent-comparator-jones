# Exact unit Jones for the half-twist fold

Let \(p:B_4\to B_3\) identify the third generator with the first.
Let \(B(t)\) be the reduced four-strand Burau matrix of a braid
\(b\), and \(U(t)\) the trace of the reduced three-strand Burau
matrix of \(p(b)\). Use the [column conventions](four-strand-trace-formula.md)
of this repository. Write \(d=\sigma_1\sigma_2\sigma_3\), so
\(F=d^4\) is the central full twist.

**Reduction.** If the closure of \(b\) is a knot, the writhe is
three and \(U(-1)=0\), then the following are equivalent.

1. \(V_{\hat b}=1\).
2. \(B(t)^4=t^4 I\) in the Laurent representation.
3. \(b^4 F^{-1}\) is in the generic reduced Burau kernel.

In particular, unit Jones detects the unknot in this class assuming
four-strand Burau faithfulness. That faithfulness is the main theorem
claimed by [Bharathram, Birman and Brendle, v2](https://arxiv.org/abs/2607.05283v2).
We treat it as a separate literature input. Neither the equivalence
nor the [finite-jet construction](four-strand-cyclotomic-jets.md)
depends on the preprint.

In fact the existence of a counterexample **within this class** is
equivalent to nonfaithfulness, by the converse construction below.
This equivalence is specific to a sector of the four-braid problem.
It gives no faithfulness criterion for the full unknot question.
The [finite-test criterion](four-strand-finite-tests.md) gives a
corresponding equivalence for specializations and derivatives.

## From one integer to the generic trace

At minus one the two three-strand generators map to
\[
 L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&0\\-1&1\end{pmatrix}.
\]
A matrix with trace zero and determinant one has projective order
two. Modulo the center \(Z=(\sigma_1\sigma_2)^3\), the three-braid
group is \(\mathrm{PSL}_2(\mathbb Z)=C_2*C_3\) under this map.
The only conjugacy class of order two is represented by
\(\Delta_3=\sigma_1\sigma_2\sigma_1\). This can also be seen from
the [cyclic normal form](../Proofs/ThreeStrandBurauMinusOne.lean).
A cyclically reduced word with at least two factors is, up to sign,
a product of nonnegative shears with diagonal entries at least one.
It cannot have trace zero. The order-three factors have absolute trace
one and the empty word has absolute trace two.

Thus \(p(b)\) is conjugate to \(Z^j\Delta_3\), giving
\(w=6j+3\). At writhe three the power vanishes and \(U(t)=0\)
identically, by multiplying the three matrices for \(\Delta_3\).
If only \(U(-1)=0\) and unit Jones are known, the
[writhe bound](four-strand-unitary-obstruction.md) first gives
\(|w|\le5\). This leaves \(w=\pm3\), related by mirroring.

## The fourth power

Suppose \(w=3\). The trace formula relative to \(d\) reads
\[
 (1+t)(V_{\hat b}-1)=t(1+t+t^2)\big(\operatorname{tr} B(t)+t\big)
\]
because the fold traces agree and \(d\) closes to the unknot.
So unit Jones gives \(\operatorname{tr} B(t)=-t\). Reciprocity
of the second characteristic coefficient gives
\[
 \operatorname{tr}(\wedge^2 B(t))
       =(-t)^3\operatorname{tr} B(t^{-1})=t^2.
\]
Together with \(\det B=-t^3\) this gives
\[
              \chi_B(X)=X^3+tX^2+t^2X+t^3.
\]
Multiplying by \(X-t\) and applying Cayley–Hamilton proves (2).
The equality of (2) and (3) follows from the
[full-twist calculation](../Proofs/FourStrandRotation.lean).

Conversely if \(B^4=t^4 I\), the matrix \(t^{-1}B\) has eigenvalues
in \(\{1,-1,i,-i\}\) over \(\mathbb C(t)\). Its trace is constant.
At \(t=1\) the generator matrices act as adjacent transpositions
in the basis of successive differences of the four coordinate vectors.
A four-cycle on the reduced permutation representation has trace
\(-1\). Thus \(\operatorname{tr}B=-t\) and the trace formula gives
unit Jones.

Under faithfulness we have \(b^4=F\), so \(b\) is periodic.
A periodic four-braid with a four-cycle and writhe three is conjugate
to \(d\) by [González-Meneses and Wiest, Lemma 3.1](https://www.numdam.org/article/ASENS_2004_4_37_5_729_0.pdf).
The other periodic family has a fixed puncture. Hence the closure
is unknotted.

## Converse at the group level

Suppose instead that the generic reduced Burau kernel \(H\) is
nontrivial. Every element has writhe zero by the determinant, so
\(H\) meets the center trivially. Evaluation at one shows its elements
are pure. Crucially, they **already lie in the kernel of folding**.
At minus one the quotient
\[
             (x,y,z)\longmapsto (x-z,y)
\]
intertwines the standard action with the folded one. This follows on
the three generators, whose induced matrices are \(L,R,L\).
Thus the three-braid \(p(h)\) acts by identity at minus one for
\(h\in H\). Its projective image is trivial, making it a central
power. The writhe is zero, so \(p(h)=1\).

By [Ito, Theorem 1](https://arxiv.org/pdf/1402.2028#page=1) applied
to \(H\) and \(d\), some \(dh\) closes to a hyperbolic knot of
arbitrarily large prescribed minimum genus and braid index four.
Both Burau blocks are unchanged, so the closure has unit Jones,
writhe three and fold \(\Delta_3\). This specializes the
[Bigelow–Ito implication](four-strand-literature-constraints.md#ito)
to the exact fold considered here. It also avoids having to show that
a prescribed commutator of a kernel element is nonidentity.

## What is checked

* [ThreeStrandBurauMinusOne](../Proofs/ThreeStrandBurauMinusOne.lean)
  proves the zero-trace case of the cyclic normal form.
* [FourStrandBurauDeterminant](../Proofs/FourStrandBurauDeterminant.lean)
  checks Cayley–Hamilton on arbitrary columns and uses the existing
  unit-Jones trace and reciprocity identities to get the fourth power.
* [FourStrandHalfTwistFold](../Proofs/FourStrandHalfTwistFold.lean)
  connects these. Theorem **form** gives the central exponent and
  writhe. Theorem **fourth** takes a word, the challenge knot and
  coefficient hypotheses, writhe three and the integer test at minus
  one. Its conclusion holds on every column at every rational
  \(t\ne0,-1\). This suffices for Laurent equality by interpolation.

The interpolation step, converse, topology, writhe bound and use of
faithfulness above are paper arguments or external results. In
particular, no faithfulness axiom is added to Lean.
