# The five-strand full-twist bound

Fix a five-strand braid with knot closure. Lean proves that among its
integral full-twist insertions, at most two twist counts can have
unit Jones polynomial. Inserting a full twist preserves the
strand permutation and hence the knot closure condition.

In the Burau parameter (t=A^{-4}), a positive full twist multiplies the reduced
Burau block by (t^5) and the one-through-strand block by (t^8).
The corresponding inverse twist acts by (t^{-5}) and (t^{-8}).
The basis identities are checked with the integer Laurent evaluator.
Each full twist adds twenty to the writhe.

Let (P_0=t^{-2}+1+t^2), let (P_1) be the reduced Burau trace
times (t+t^{-1}), and let (P_2) be the one-through trace. If a
twist count (m) gives unit Jones, the coefficient equation is
[
 P_0+t^{5m}P_1+t^{8m}P_2=t^{-h-10m},qquad h=w/2.
]
At (t=1), the two shifted terms have values (-2) and (0)
for a knot. The second Laurent moment gives a quadratic equation
in (m) with leading coefficient (-150). If two distinct counts
(m,n) give unit Jones, Lean verifies the more precise relation
[
  150(m+n)=10M_1(P_1)+16M_1(P_2)-20h,
]
where (M_1) is the first Laurent moment. Three distinct counts
would give incompatible sums.

The new and changed Lean modules compiled with Lean 4.36.0 and
passed kernel replay. The full-twist theorems use
only standard Lean axioms. The unrestricted detection problem
remains open.

## Spacing and the paired Burau trace

Two unit-Jones twist counts on the same five-strand knot must differ by
exactly two. For a positive difference `d`, fold the Laurent exponents
modulo `3d` and compare the two equations after shifting the first by
`8d`. The two nontrivial block terms and the monomial on the right
agree after folding. The base term `t⁻² + 1 + t²` has a nonzero
constant residue while its shift has zero constant residue for `d ≥ 3`.
The alternating weight on exponent classes modulo four, which computes
one coordinate of the specialization at `t² = -1`, then forces `d`
to be even. This leaves `d = 2`.

For this pair, put `r = t^(-writhe/2)` for the lower twist and
`ti = t⁻¹`. At nonzero rational `t` with `t⁶ ≠ 1`, the lower twist's
reduced Burau trace is

```text
-ti¹¹ (1 + t⁴ + t⁸ + t¹²) + r ti²⁹ (1 - t² + t⁴)(1 + t¹² + t²⁴).
```

The pair would contain a counterexample to Jones unknot detection.
Its writhes differ by forty, so the verified writhe bound of four for
five-strand unknot representatives excludes both knots being unknots.

The spacing, trace, and nontriviality theorems passed separate kernel
replay with Lean 4.36.0 and use only the permitted axioms.

## Centrality and powers

The signed five-strand full twist is central in the fixed-width Artin
quotient. The proof slides each positive generator through the rotation
word, using the Artin relations, and then passes to inverses and arbitrary
words. Centrality gives `fullTwistInsertion_power_split`: when both a
twist count and a power exponent have a positive common factor `d`,
the twisted power is Artin-equivalent to a literal `d`th power. These
two declarations passed kernel replay and use only `propext` and
`Quot.sound`.

## Uniqueness at a primitive sixth root

Two distinct twist counts cannot both have unit Jones polynomial.
[FiveStrandBurauSixthRoot.lean](../Proofs/FiveStrandBurauSixthRoot.lean)
uses the rational algebra with basis \(1,t\), where \(t^2=t-1\).
It checks the eight signed Burau generators against a positive
Hermitian form and proves that every reduced Burau word has trace
of squared modulus at most sixteen at this specialization.

[FiveStrandFullTwistUniqueness.lean](../Proofs/FiveStrandFullTwistUniqueness.lean)
turns the forced rational trace of a twist pair into a Laurent
coefficient identity. Multiplication by \(t^6-1\) and the finite support
of the Laurent coefficients justify the identity also at the exceptional
parameters. At the primitive sixth root the forced trace is \(6r-t\),
where \(r\) is a sixth root of unity. The six cases have squared modulus
at least twenty-five. This proves that at most one integral full-twist
insertion into a five-strand knot word has unit Jones polynomial.

Both modules compiled and passed independent kernel replay. The positive
form and the uniqueness theorem use only Comparator-permitted axioms.
