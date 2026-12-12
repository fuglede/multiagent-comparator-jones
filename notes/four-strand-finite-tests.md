# When can finitely many Jones evaluations and derivatives suffice?

Consider knot closures of four-braids of writhe three with folded
trace zero at minus one. Equivalently, at this writhe the fold is
conjugate to the three-strand half twist. Let \(S\subset\mathbb C^*\)
be a finite nonempty set closed under inversion. At each point compare
the value and any prescribed finite number of derivatives with those
of 1.

**Finite-test criterion (paper proof).** On this class the test detects
the unknot **if and only if** at least one of the specializations
\(\rho_a:B_4\to\mathrm{GL}_3(\mathbb C)\), \(a\in S\), of the reduced
Burau representation is faithful. Higher derivatives do not change
this yes-or-no criterion. If the test fails, it admits hyperbolic
knots of braid index four of unbounded genus.

**Unconditional example.** For every positive even \(M\) and \(r\ge1\)
there are such hyperbolic knots with
\[
  0\ne V_K(t)-1\quad\text{divisible by}\quad
  \big((t^M-1)(t-2)(2t-1)\big)^r .                            \tag{1}
\]
The word construction before imposing hyperbolicity takes
\(O((M+1)r^2)\) crossings. Thus one can include both 2 and its reciprocal
in the [finite root-of-unity obstruction](four-strand-cyclotomic-jets.md).
The derivative order in (1) is a lower bound. For an *exact* first
nonzero order at minus one use the root-of-unity construction.

Neither statement requires assuming the generic representation is
faithful. The proof uses a short conjugation argument to avoid losing
the distinction between exact Jones equality and agreement on a finite
set.

## Sufficiency of one faithful specialization

Write \(d=\sigma_1\sigma_2\sigma_3,\ D=\rho(d)\), and let
\(p:B_4\to B_3\) denote folding. The [half-twist fold calculation](four-strand-half-twist-fold.md)
gives, for the braids \(b\) under consideration,
\[
 (1+t)(V_{\hat b}-1)=t(1+t+t^2)\big(\operatorname{tr}\rho(b)+t\big).
                                                               \tag{2}
\]
A faithful specialization \(a\) cannot be a root of unity since
\(\rho(d^4)=t^4 I\). In particular all factors in (2) are regular
and nonzero there and at \(a^{-1}\). If both evaluations agree with 1,
the traces are \(-a\) and \(-a^{-1}\). Reciprocity gives the second
characteristic coefficient \(a^2\) at \(a\), so Cayley–Hamilton gives
\(\rho_a(b)^4=a^4 I\). By faithfulness \(b^4=d^4\), forcing unknot
closure as in the half-twist argument. Only the two values were used.

## A bounded conjugation lemma

Work over \(K=\mathbb Q(t)\), and let \(X\) be any nonscalar three by
three matrix over \(K\). The span of
\[
     \rho(g)X\rho(g)^{-1}
     \quad\text{for positive words }g\text{ of length at most eight}
                                                               \tag{3}
\]
includes every traceless matrix. The empty word is allowed.

Indeed the spaces for successive length bounds increase from dimension
one and stabilize as soon as two successive dimensions agree, by left
multiplication of words. The ambient dimension is nine. Thus the span
in (3) is invariant under conjugation by all generators.

Write \(\rho(\sigma_i)=I-(1+t)P_i\), with rank-one idempotents
\(P_i=e_i v_i\), and rows
\[
 v_1=(1,-1/x,0),\quad v_2=(-t/x,1,-1/x),\quad
 v_3=(0,-t/x,1),\qquad x=1+t .
\]
On matrices the conjugation eigenvalues are \(1,-t,-1/t\).
The two nontrivial eigenspace projections are
\(Y\mapsto P_iY(I-P_i)\) and \(Y\mapsto(I-P_i)YP_i\).
They preserve the span by interpolation in the conjugation operator.
Subtracting shows invariance under the Lie action
\(Y\mapsto P_iY-YP_i\).

The \(P_i\) generate the whole matrix Lie algebra. For adjacent \(i,j\)
the double Lie bracket
\[
 [P_i,[P_i,P_j]]=P_iP_j+P_jP_i-2(v_i e_j)(v_j e_i)P_i
\]
together with the single Lie bracket gives both products. Thus
\(e_i v_j\) is obtained in both directions along each edge. Bracketing
\(e_1 v_2\) with \(e_2 v_3\) gives \(e_1 v_3\), since \(v_3 e_1=0\),
and likewise in reverse. The three rows form a basis, with determinant
\((1+t^2)/x^2\).

It follows that the span in (3) is a Lie ideal containing a nonscalar.
For completeness, if it only provides a nonscalar diagonal matrix
initially, bracket with an elementary matrix to obtain an off-diagonal
entry. The Lie action of \(\operatorname{diag}(0,1,3)\) separates all
six off-diagonal positions by distinct nonzero eigenvalues. Extract one
matrix unit by interpolation. Brackets with arbitrary matrix units then
give all off-diagonal units and all diagonal differences. This proves
the lemma.

Two consequences will be useful. Here brackets of braids are group
commutators.

* If \(u,v\) have nonscalar generic matrices, some \(g\) as in (3)
  makes \([u,gvg^{-1}]\) generically nonscalar. Otherwise each
  commutator would be scalar of determinant one, hence identity over
  \(\mathbb Q(t)\). Then \(\rho(u)\) would commute with all traceless
  matrices by (3), a contradiction.
* If \(\rho(u)\) is nonscalar, some \(g\) as in (3) gives
  \(\operatorname{tr}(D(\rho(gug^{-1})-I))\ne0\).
  Apply (3) to \(\rho(u)-I\). The trace pairing with the nonscalar
  matrix \(D\) cannot vanish on all traceless matrices.

The conjugators can be found by maintaining a basis of the span and
conjugating each new basis member by the three generators. At most
nine basis members are processed.

## Combining specializations and raising the order

Call a braid a seed for a set of parameters if its generic matrix is
nonscalar and its matrix is identity at each of those parameters.
If two sets have seeds, the first consequence of (3) gives a seed for
the union by one commutator, since the specializations are homomorphisms.
If one input is pure and folds to identity then so does the result.

For all \(M\)-th roots together, with \(M\) even, use
\[
                 [(\sigma_1\sigma_2)^6,\sigma_3^M].
\]
The second factor specializes to identity away from minus one among
these roots. At minus one the first factor is identity. For that last
claim the plane on the first two coordinate vectors has eigenvalue
\(t^6\) for the first factor, and the fixed vector
\((1,1+t,1+t+t^2)^t\) completes a regular basis there. The commutator
is pure and folds to identity. It is generically nonscalar by the
nonzero leading Lie bracket \([E,F]\) in the
[local plane calculation](four-strand-cyclotomic-jets.md#the-local-two-dimensional-calculation).

Suppose all specializations in \(S\) are unfaithful. If the *generic*
kernel is nontrivial, the [converse at the group level](four-strand-half-twist-fold.md#converse-at-the-group-level)
already supplies hyperbolic counterexamples with exact equality.
Otherwise the generic representation is faithful. For each non-root
\(a\in S\), take a nonidentity member of the specialized kernel. It
has nonscalar generic matrix, since a generic scalar would imply
centrality by faithfulness, while no nontrivial power of \(d^4\)
is in the kernel at \(a\). Hence these are seeds. Combine them with
the root seed, including minus one in the test set regardless of
whether it was requested. This proves existence of a single pure
seed in the kernel of folding.

For (1) we can dispense with the case split. Use the root seed and
[Bigelow's specialized word, §6](https://arxiv.org/pdf/math/0012086)
at \(2,1/2\). The [Lean check](../Proofs/FourStrandSpecializedSeed.lean)
verifies both identities and the first diagonal entry
\(-247922164830679/43046721\) at 3. Since this commutator has determinant
one, the latter value proves generic nonscalarity. In particular (1)
does not rely on any faithfulness conjecture or preprint.

To raise the order, replace a seed \(u\) by \([u,gug^{-1}]\) with
\(g\) from the first consequence of (3). At each point the order
of vanishing of the matrix minus identity at least doubles, by
\[
            [P,Q]-I=(PQ-QP)P^{-1}Q^{-1}.
\]
The length changes from \(\ell\) to at most \(4\ell+32\).
Stop once \(2^j\ge r+1\), taking \(r\) large enough for the desired
jets. The length is \(O((\ell_0+1)r^2)\).
Use the second consequence of (3) to conjugate the result once more,
obtaining \(h\). Then \(dh\) closes to a knot with the required fold,
and (2) gives \(V_{\widehat{dh}}\ne1\) with vanishing order at least
\(r\) for the difference at every point. Only minus one can lose an
order. For (1) the separate factors combine in the integer Laurent
ring by primitivity and coprimality over the rationals. The initial
length there is \(O(M+1)\).

Finally let \(l\) exceed both \(r+1\) and the finite vanishing order
of \(V_{\widehat{dh}}-1\) at minus one plus one. Intersect the pure
fold kernel with the matrix kernels through order \(l-1\) at all
points including minus one. This is a nontrivial normal subgroup by
the same doubling construction, with trivial intersection with the
center. Inserting a member preserves the required jets and the first
nonzero coefficient at minus one. The [Dehornoy order argument](four-strand-cyclotomic-jets.md#passing-to-hyperbolic-knots-of-unbounded-genus)
now gives hyperbolic knots of arbitrarily large genus, still of braid
index four. This proves necessity and (1). The length bound refers to
the initial polynomial witnesses, before this geometric step.

## Direct example

For \(M=6\) let \(u\) be Bigelow's 106-letter word, let \(v\) be
the root seed and start at \(w=[u,v]\). Twice replace \(w\) by
\([w,\sigma_1w\sigma_1^{-1}]\). The resulting word \(dw\) has length
4567 before reduction. The [Laurent check](../scripts/four-strand-cyclotomic-jets.py)
multiplies the generator matrices, obtains a nonzero Jones difference
with extreme exponents \(-678,686\), and performs all six exact
divisions needed for (1) with \(r=3\). This checks one explicit
witness independently of the span argument. The general theorems
above are paper proofs.
