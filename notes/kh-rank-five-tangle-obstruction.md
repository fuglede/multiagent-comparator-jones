# Rank-five Alexander and tangle constraints

The [small-rank obstruction](kh-small-rank-obstruction.md) gives
reduced instanton rank five and Alexander polynomial one under its
geometric hypotheses. At the positive genus, the vanishing Alexander
Euler coefficient forces the nonzero top summand to have even
dimension. Symmetry gives the same dimension at the negative genus,
and the center has odd dimension. The five available generators force
dimensions two, one, and two in degrees \(-g,0,g\). At genus one with
top rank two, the Alexander coefficient at degree one is \(2\) or
\(-2\), so \(g\ge 2\). [Baldwin–Sivek, Propositions 2.4 and 4.3](https://arxiv.org/html/2211.03743v2)

There are two routes to unreduced instanton rank ten. The first
Alexander maps have shifts \(1\) and \(-1\). They vanish because the
occupied degrees have no adjacent pair, and the cone has rank ten.
The next-to-top nonvanishing theorem gives a second route. A rank of
at most \(5+2\cdot2=9\) would force a nonzero summand in degree
\(g-1\). That degree is unoccupied, so the rank is at least ten.
The unreduced spectral-sequence rank balance and basepoint rank
balance then give rank ten at both ends. They force every unreduced
page differential and the connecting map to have zero rank.
[Bhat–Li–Ye, Theorem 1.4 and Proposition 1.10](https://arxiv.org/html/2512.24206v1)

The Bar–Natan rank formula forces zero exponent-one summands. The
[cyclic coefficient model](../Proofs/KhovanovTangleModuleRank.lean)
represents the free polynomial summand and the truncated cyclic
summands explicitly. If a target has at most one cyclic summand,
every two vectors killed by multiplication by \(H\) are dependent.
On the source, the top monomials of two summands of exponent at least
two are independent and are themselves multiples of \(H\). The two
factorizations of multiplication by \(H\) transport this independence
to the target kernel. This forces at least two target summands. Thus
one plus twice the target count is at least five.
[Iltgen–Lewark–Marino, Theorem 1.1](https://arxiv.org/abs/2110.15107) ·
[Kotelskiy–Watson–Zibrowius, Proposition 9.3](https://arxiv.org/abs/1910.14584) ·
[Gujral–Wang, Lemma 3](https://arxiv.org/html/2310.06163v1)

[Lean](../Proofs/KhovanovRankFiveInstanton.lean) checks the finite
grading argument and the rank deductions from these inputs. The
classification, nonvanishing implication, spectral-sequence and
basepoint rank balances, cyclic decompositions, and factorization
identities appear as hypotheses. The targeted build and kernel
replays passed with Lean 4.36.0, and the axiom audit reported only the
permitted Lean axioms. A checked example also exhibits both
factorizations when two exponent-one summands disappear, explaining
where their absence enters the bound.

## Rank of the multiplication cones

The [cone calculation](../Proofs/KhovanovTangleModuleCone.lean)
identifies homology of multiplication by \(H^d\) with a finite
rational coordinate space. A class records the last \(\min(d,a_i)\)
coefficients in each summand of the kernel and the first
\(\min(d,a_i)\) coefficients in each summand of the receiving vector.
It also records the first \(d\) coefficients of the free summand in
the receiving vector. Shifting down constructs a boundary preimage
when all the recorded residue coefficients vanish. Lean proves that
the coordinates give a linear bijection with exactly
\(d+2\sum_i\min(d,a_i)\) slots, even for an empty list of torsion
summands. Thus the \(H\) cone has rank \(1+2m\) for \(m\) positive
exponents, and the \(H^2\) cone has rank twice that minus twice the
number of exponent-one summands. These are the algebraic counts in
[Kotelskiy–Watson–Zibrowius, Proposition 9.3](https://arxiv.org/pdf/1910.14584#page=81).

The rank-five collapse and replacement statements now take the cone
models directly. Identifying their homology with the rational knot
homologies and supplying the instanton and tangle comparison maps
remain geometric inputs. Targeted builds, kernel replays, and the
axiom audit passed. Small Lean examples give ranks five and eight
for exponents \(1,3\), and unreduced rank ten for exponents \(2,3\).
