# The unit Jones polynomial on three strands

Let $K$ be a one-component closure of a three-strand braid. Let $\chi$ be
the maximal Euler characteristic of an oriented Seifert surface for $K$.
For a knot, $\chi=1-2g(K)\leq 1$.

## Degree reduction

Stoimenow defines $V(t)=P(t,t^{1/2}-t^{-1/2})$ with $V$ of the unknot equal
to 1. This is the same normalized polynomial as in the challenge, which
uses $t=A^{-4}$. In particular, if $\ell,h$ are twice the minimum and maximum
$t$-degrees, their coefficients occur at $A^{-2\ell}$ and $A^{-2h}$.
Mirroring flips crossing signs and takes $A$ to $A^{-1}$, so it exchanges
$(\ell,h)$ with $(-h,-\ell)$.
[Stoimenow, polynomial conventions and Theorem 3.5](https://stoimenov.net/stoimeno/homepage/papers/mwf.pdf#page=22)

Apply Stoimenow's Theorem 3.5 to the nonsplit closure. For the mixed case,
use a shortest band word supplied by the normal-form discussion in the
preliminaries and the genus theorem recalled there. Its length is $3-\chi$.
Both signs occur in this word if $K$ is neither strongly quasipositive nor
strongly quasinegative. As each band contributes its sign to the writhe,
the mixed word has $|w|\leq (3-\chi)-2=1-\chi$. Writhe is invariant under
braid conjugacy, hence the hypotheses in the last three rows exhaust the
mixed possibilities.
[Local TeX, labels brt and Hh](../background/papers/stoimenow-closed-three-braids/source/mwf.tex)

| Case in Theorem 3.5 | Consequence for doubled degrees | Consequence of $V=1$ |
| --- | --- | --- |
| Part 1, strongly quasipositive | $\ell=1-\chi$ | $\chi=1$ |
| Part 1, strongly quasinegative | $h=\chi-1$ | $\chi=1$ |
| Part 3, mixed with $\lvert w\rvert<1-\chi$ | $h-\ell=2(3-\chi)$ | Impossible for $\chi\leq1$ |
| Part 4, mixed with $w=1-\chi$ | $h=5-3\chi$ | Impossible for $\chi\leq1$ |
| Part 4, mixed with $w=\chi-1$ | $\ell=3\chi-5$ | Impossible for $\chi\leq1$ |

The arithmetic in the table is checked by
`Jones.ThreeStrand.chi_eq_one_of_degree_cases`. Each extremal coefficient
of a unit polynomial can be nonzero only at exponent zero.

## Shortest band word and Markov reduction

Xu's three-braid normal form has a shortest band word in its conjugacy
class. The genus result recalled after the normal form in Stoimenow's
preliminaries gives a Seifert surface with maximal Euler characteristic
from this word. Three disks and $m$ bands give $\chi=3-m$. With $\chi=1$,
the word has two signed bands. The band basis is $a=\sigma_1$,
$b=\sigma_2$, $c=bab^{-1}=a^{-1}ba$. This is the diagonal generator
written explicitly in Stoimenow's proof of Theorem 3.1 in the local
source. Xu's paper is *The genus of closed 3-braids*, J. Knot Theory
Ramifications 1 (1992), 303–326.
[Local TeX, braid representations and Xu's form](../background/papers/stoimenow-closed-three-braids/source/mwf.tex)

The bands act on the endpoints by $(12)$, $(23)$, and $(13)$. The sign
of a band does not affect this action. Two equal band labels yield the
identity permutation and three closure components. Two distinct labels
yield a 3-cycle. Lean checks the component counts using the repository's
crossed-row graph on the 36 signed ordered pairs.

A cyclic move exchanges the order of the two bands. For a pair containing
$a,c$, expand $c^t=a^{-1}b^t a$, cycle the final $a$ to the front, and
cancel inverse letters to obtain $a^s b^t$. For $b,c$, use
$c^t=b a^t b^{-1}$ and cycle the final $b^{-1}$ to the front to obtain
$b^s a^t$, then cycle the pair. For the $a,b$ pair the braid is already
a pair of successive stabilizations of the one-strand unknot. Lean
constructs each Artin, cycle, and stabilization move for both signs.

The final [Lean reduction](../Proofs/ThreeStrandDetection.lean) treats the
degree conclusions and the existence of the shortest band representative
as explicit hypotheses. It checks the mirror identity for the challenge
state sum, the arithmetic at polynomial 1, and all Markov reductions.
Formalizing Stoimenow's degree theorem and the Xu–Bennequin
minimal-surface input would make the three-strand result unconditional
in the repository.
