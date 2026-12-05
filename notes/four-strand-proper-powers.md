# Proper powers of four-strand braids

Lean proves that the knot closure of a proper power of a four-strand braid
has nonunit Jones polynomial. The exponent can be any natural number
greater than one. The seed braid may have any closure.

The first Laurent trace derivative at the Burau parameter minus one is
integral for each block. Evaluate in pairs of integers that retain the
value and the first derivative. Multiplication of these pairs implements
the product rule. For either block, let M be the matrix of the seed,
A its value at minus one, and B its derivative there. Cyclicity of trace
gives

```text
tr((M^n)')(-1) = n tr(A^(n-1) B).
```

Consequently the folded trace derivative minus the standard trace
derivative is divisible by n. The existing first-order unit-Jones
condition forces this difference to be 1 or -1 for a knot closure.
Markov invariance then excludes a four-strand proper-power representative
of any knot with unit Jones polynomial, including representatives obtained
after changing braid width.

The proof uses the Laurent trace identity from
`four-strand-unit-constraints`. The two rational trace evaluation theorems
share their evaluation proofs with the integer first-derivative
specialization.

Both changed modules compiled and passed targeted kernel replay on the
pinned Lean 4.36.0 toolchain. The three public proper-power theorems use
only Comparator-permitted axioms. The downstream four-strand modules
rebuilt, and task lint and whitespace checks passed.

## Signed full twists of powers

Let p be the n-fold power of a four-strand word w, and let m be the
integer full-twist index. Write tau for the folded trace of p at minus
one. Lean checks that the signed twist adds the integer
`2*m*(2-tau)` to the difference of the two trace derivatives. A knot
with unit Jones in this family must satisfy

```text
2*m*(2-tau) = (-1)^(-(writhe(p)+1)/2)  (mod n).
```

In particular, the correction is coprime to n. The folded matrix at
minus one has determinant one. Cayley–Hamilton gives the trace recurrence
for its powers, so a seed trace congruent to two modulo any integer
retains that congruence under powers. A common divisor greater than one
of n and the seed trace minus two therefore excludes every signed
full-twist index.

For the seed `sigma_1 sigma_2 sigma_3^-1` the folded trace is two.
Lean checks that every signed full twist of every odd proper power of
this seed closes to a knot with Jones polynomial different from one.
The closure permutation proof uses the exponent modulo four.

The updated module compiled and passed targeted kernel replay. The
congruence, coprimality, trace recurrence, divisor obstruction and
mixed rotation family use only permitted axioms.
