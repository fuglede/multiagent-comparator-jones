# Literature audit for four-strand unit-Jones knots

## Conventions

Let `B` be the challenge's bracket variable and let `t = B^(-4)`
be its Jones and reduced Burau parameter. The writhe `w` is the
sum of the signs in the chosen four-strand braid. The normalized
Jones state sum uses `(-B^3)^(-w)` and the unknot has value one.
Index `i-1` in a Lean braid word corresponds to the Artin generator
`sigma_i`. These agree with the Jones conventions in the three-strand
audit. [Three-strand conventions](three-strand-detection.md) · [Lean trace and writhe normalization](../Proofs/FourStrandJonesTrace.lean)

Write `H(q,a)` for the normalized fundamental HOMFLY-PT polynomial
of Korzun, Lanina and Sleptsov (KLS). Their HOMFLY variable `A` is
written `a` here. At `a = q^2` take `q = B^2` and hence
`t = q^(-2)`. Dividing each of their Hecke generators by `q` gives
eigenvalues `1` and `-q^(-2)` in the standard Burau block of the
Jones specialization. In the Alexander formula of their Burau section,
their generator matrices instead use the Burau parameter `q^2`.
The Alexander polynomial of a knot is reciprocal when normalized by
symmetry and value one at `t=1`. Its determinant formula for a
four-strand word `b` in the challenge parameter is
`det(I - Burau_t(b))/(1+t+t^2+t^3)` up to a Laurent unit. Before
normalization, the unit can be a power of `t` with either sign.
[KLS, equations Alexander, b1, R-matrix2, HOMFLYhowR4](../background/papers/closed-four-braids/source/main-7.tex) · [Morier-Genoud, Ovsienko and Veselov, Discussion, Burau formula](../background/papers/burau-q-rationals/source/paper.tex)

## Korzun, Lanina and Sleptsov

**Unit Jones and Alexander imply unit HOMFLY-PT. Checked proof with the
support-count step made explicit.** For a knot represented on four
strands, the normalized equalities `V = 1` and `Delta = 1` imply
`H = 1`. The conventions above make these statements invariant under
the parameter inversion used in the Alexander determinant formula.

1. For a knot the HOMFLY-PT exponents of `a` are even. This follows
   from the skein relation by changing the sign of `a` and using the
   component parity in the oriented smoothing. The same argument for
   the sign of the skein variable `q-q^(-1)` gives symmetry in
   `q` and `q^(-1)`. The normalized rank-one specialization gives
   `H(q,q) = 1`, also seen directly by substituting the constant
   link value one in the specialized skein relation.
2. Symmetry gives `H(q,q^(-1)) = 1`. The Jones specialization gives
   `H(q,q^2) = 1` and, by the same symmetry, `H(q,q^(-2)) = 1`.
   At `a=1` the HOMFLY skein relation is the Conway relation with
   variable `q-q^(-1)`. With the unknot value one this gives the
   normalized Alexander specialization.
3. Put `X = a^2`. Over the rational function field in `q`, the
   five specializations make `H-1` divisible by the product of the
   five linear factors at `1, q^2, q^(-2), q^4, q^(-4)`.
   The theorem of Morton and Franks–Williams bounds the `a`-span
   of this four-strand closure by six. Thus `H` uses at most four
   consecutive `X`-degrees and `H-1` has at most five nonzero
   monomials.
4. To justify the support count in the Four strands subsection, specialize at a real
   `q > 1` where a nonzero coefficient of `H-1` survives. If
   `H-1` is formally nonzero such a choice exists. The five roots
   are positive and distinct. Multiplying by a power of `X` gives
   an ordinary polynomial with at most five nonzero terms, so
   Descartes' rule of signs gives at most four positive roots.
   This contradiction proves the result.

The article compresses the last step into a lower bound on the number
of terms. Descartes' rule supplies that bound even with cancellation
between Laurent coefficients. For `four-strand-unit-constraints`,
unit Jones restricts the possibilities to nonunit Alexander or unit
HOMFLY-PT. The determinant test uses the full Burau matrix.
[KLS, equations Hrelation, Alexrel, difexp, symmetryHfun, difexp2, MFW, and sec:four-strand first theorem](../background/papers/closed-four-braids/source/main-7.tex) · [MFW references in the KLS bibliography](../background/papers/closed-four-braids/source/main-7.bbl)

**The cyclotomic families exhaust the polynomial solutions. Proof with
an omitted exhaustion step, supplied here.** If the Jones polynomial
is one, let `P(X)` be the monic product of the four factors at
`q^2, q^(-2), q^4, q^(-4)`. It has constant coefficient one.
The displayed recurrence in the Four strands subsection determines `F` once the support
orientation and its degree are fixed. To justify that these are the
only possibilities, apply the same positive-root bound with these
four roots. If `H-1` is nonzero, it needs five terms. Thus `H`
has exactly four consecutive nonzero degrees and its degree interval
omits zero. Otherwise `H-1` would have at most four terms. After
inverting `X` if necessary, the four degrees are
`m+1, m+2, m+3, m+4` for `m >= 0`.

The printed coefficient `C_4` of `X^2` in equation (3.10),
the expansion following `ShDE`, omits two units. In the product
`P`, the pairs `q^2*q^(-2)` and `q^4*q^(-4)` each contribute
one. The correct coefficient is
`q^6 + q^2 + 2 + q^(-2) + q^(-6)`. The recurrence below uses
the coefficients of this corrected product.

Now `H = 1 + P F`, with `F` an ordinary polynomial of degree
`m`, and `F` is the truncation of `-1/P` through degree `m`.
Writing `[j]_q = (q^j-q^(-j))/(q-q^(-1))`, the coefficient of
`X^n` in `1/P` is `[2n+4]_q [n+3]_q [n+1]_q / ([3]_q [4]_q)`.
Indeed, expanding the numerator of the three q-integers makes it
a linear combination of the four geometric sequences with ratios
`q^4, q^2, q^(-2), q^(-4)`. The sequence therefore satisfies the
recurrence of `1/P`, with the value one at `n=0` and zeros at
`n=-1,-2,-3`. Inversion gives the other family since
`P(X^(-1)) = X^(-4) P(X)`. This establishes exhaustion at the
polynomial level. Realization by knots in either family remains
conjectural.

The character expression in equation HOMFLYhowR4 places the four
`X`-degrees in the interval starting at `(-w-3)/2`. A four-term
solution with positive degrees therefore has `w = -2m-5`, and the
negative-degree family has `w = 2m+5`. For
`four-strand-unit-constraints`, a unit-Jones braid with writhe in
`[-3,3]` must have unit HOMFLY-PT. The repository checks the
corresponding explicit trace constraint at fixed `q=4`.
[KLS, sec:four-strand equations difF, CycF, ShDE, eq1, eq2 and sec:4-strandChExp](../background/papers/closed-four-braids/source/main-7.tex) · [Lean fixed-parameter trace certificate](../Proofs/FourStrandTraceCertificate.lean)

## Bigelow

The [half-twist fold argument](four-strand-half-twist-fold.md)
uses the quotient at minus one to put every generic four-strand
Burau kernel element in the kernel of folding directly. It also
discusses the [2026 faithfulness preprint](https://arxiv.org/abs/2607.05283v2).

**Equifaithfulness of the Laurent representations. Proof with a
stated gap.** Bigelow's proposition in §1 and proof in §3 identify the
standard reduced Burau representation as the `(3,1)` summand and
the `(2,2)` summand with the reduced Burau representation after
folding `sigma_3` onto `sigma_1`. The `(2,1,1)` summand has the
same kernel as `(3,1)` by the reflection result cited from Long and
Paton. For a nonidentity Laurent Burau kernel element `beta`, the
commutator with `(sigma_1 sigma_2)^3` has zero writhe, vanishes in
the folded summand by centrality on three strands, and acts trivially
in the two one-dimensional summands and the two three-dimensional
summands. Bigelow explicitly leaves the asserted nonidentity of that
commutator unproved. The forward implication from Burau faithfulness
follows directly by inclusion of the `(3,1)` block. For
`four-strand-kernel-candidates`, the commutator calculation explains
the exact Jones preservation used in the candidate criterion.
[Bigelow, local TeX label equifaithful and its proof](../background/papers/bigelow-jones-unknot/source/paper.tex)

**Specialized kernels. Checked exact example and root-of-unity
argument.** Bigelow's §6 uses the Burau parameter `q_B = t`.
The fork and noodle pairing for Figure `q=2` has both 2 and
`1/2` as exact roots. The corresponding 106-letter word from his
commutator formula has identity reduced Burau matrix at both
parameters, and its matrix at `t=3` certifies that it is a
nonidentity braid. These finite checks are formalized in
`BigelowSpecializationExample.lean` at commit `86a4e30`.
For a root of unity `t`, a nonzero power of the four-strand central
full twist has identity Burau matrix since the full twist acts by
`t^4 I`. The nonzero power has nonzero writhe and is a nonidentity
braid. Bigelow's remark about other numerical values reports the
limits of his search. For `four-strand-unit-constraints`, these
examples explain why a specialized kernel cannot stand in for the
Laurent kernel.
[Bigelow, §6, theorem special and figure q=2](../background/papers/bigelow-jones-unknot/source/paper.tex) · [Lean example at 86a4e30](https://github.com/fuglede/multiagent-comparator-jones/blob/86a4e30/Proofs/BigelowSpecializationExample.lean) · [Datta, Lemma 2.7](https://arxiv.org/pdf/2209.10826v1#page=16)

## Ito

**Existence of a nontrivial closure in the coset of an unknot braid.
Checked proof, using the cited order and mapping-class theorems.**
Given a nontrivial, noncentral normal subgroup `N` of `B_n` and an
`n`-strand braid `alpha` with unknot closure, for each positive
genus threshold there is a pure `beta` in `N` whose insertion
`alpha beta` closes to a hyperbolic knot of at least that genus
and braid index exactly `n`. Theorem 3 and the pure subgroup
give a sufficiently large pseudo-Anosov element in the Dehornoy
ordering. A sufficiently large power can also make the product with
`alpha` pseudo-Anosov, by the Papadopoulos theorem cited in the
proof. Theorem 2 supplies genus, braid-index and hyperbolicity
bounds. Purity keeps the closure permutation of `alpha`, so the
closure of the product is a knot.

The formal Burau kernel is normal. It has trivial intersection with
the center, since `det(Burau_t(b)) = (-t)^w` and the central full
twist has writhe 12. If the kernel is nontrivial, Ito's Theorem 3
can first be applied to this subgroup to choose a pseudo-Anosov
`beta` for Bigelow's construction. A pseudo-Anosov braid cannot
preserve the essential curve enclosing the first three punctures.
Conjugation carries its Dehn twist to the twist about the image
curve, so this choice makes the commutator nonidentity. This
suffices for the existence assertion even with Bigelow's omitted
step for an arbitrary `beta`. The generic Jones kernel then
contains a nonidentity element and is noncentral because it is
contained in the ordinary Burau kernel. Ito's Theorem 1 applied
to the Jones kernel and `sigma_1 sigma_2 sigma_3` yields the
conditional four-strand unit-Jones counterexample of Corollary 3.

For `four-strand-kernel-candidates`, Ito supplies existence over
the whole generic kernel, conditional on its nontriviality. The
fixed-word Lean criterion `counterexample_of_kernelCandidate`
requires a proof of Markov nontriviality for its particular insertion.
Ito's publication is Math. Z. **280** (2015), 347–353. The arXiv
copy uses the arXiv nonexclusive distribution license and is cited
by identifier.
[Ito, Theorems 1–3 and Corollary 3, arXiv:1402.2028v1](https://arxiv.org/abs/1402.2028v1) · [Lean candidate at 86a4e30](https://github.com/fuglede/multiagent-comparator-jones/blob/86a4e30/Proofs/FourStrandKernelCandidates.lean)

## Datta

**Kernel exclusions for normal positive parts. Checked deduction
from the preprint's leading-coefficient theorem.** Theorem 1.4 of
the unrefereed v1 preprint excludes a nonidentity `g = D^k s`
from the ordinary Burau kernel if `k >= 0` or if the positive
part `s` is normal under Definition 1.3. Here `D` is the
Garside half twist, and normality is a list of conditions on the
lexicographically least positive Artin word. Theorem 1.5 also gives
the stated exclusions modulo each odd prime. For normal `s`,
the rational specialization excludes denominators with at least
one odd prime factor. The rational-root argument in §2.2 uses a
nonzero off-diagonal leading coefficient modulo that odd prime,
supplied by Theorem 2.9. The long path-cancellation proof of Theorem
2.9 is an input to this audit. The claimed word-length density is
stronger than the individual exclusion. The codimension discussion
after Definition 1.3 does not provide a count on signed word-length
spheres. Treat the density inference as a proof with a stated gap.

Datta's generator matrix has exceptional eigenvalue `q_D` instead
of the challenge's `-t`, so set `q_D = -t`. More explicitly, if
`R_i` is the challenge generator matrix on columns and
`S = diag(1,t,t^2)`, Datta's generator at `q_D=-t` is
`S R_i^T S^(-1)`. With both matrix products written in word order,
compare his normal form of the reversed Artin word with the
challenge action. Reversing the word negates neither the individual
Artin signs nor the writhe. For `four-strand-kernel-candidates`,
these exclusions restrict the normal forms of potential kernel
words, while the length-density claim gives no certificate for a
specified braid.
[Datta, Definitions 1.1–1.3, Theorems 1.4–1.5, §2.2 and Theorem 5.29, arXiv:2209.10826v1](https://arxiv.org/abs/2209.10826v1)
