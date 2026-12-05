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
