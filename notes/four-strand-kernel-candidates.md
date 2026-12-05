# Four-strand Burau kernel candidates

This formalizes the algebraic part of the commutator construction in
[Bigelow's paper](../background/papers/bigelow-jones-unknot/source/paper.tex).
Let `h = (σ₁σ₂)^3` be the full twist on the first three strands. For an
input word `w` and a four-strand base word `u`, define

```text
kernelInsertion w u = h w h⁻¹ w⁻¹ u.
```

[FourStrandKernel.lean](../Proofs/FourStrandKernel.lean) checks that the
commutator acts trivially on the folded two-dimensional block because
that block sends `h` to the scalar `t³`. It also acts trivially on
the three-dimensional block whenever `w` does. The commutator has
zero writhe and identity strand permutation. The
[four-strand trace formula](four-strand-trace-formula.md) then gives
equality of Jones evaluations with `u` at every nonzero rational
bracket parameter. The sparse Laurent interpolation lemma upgrades
that equality to the exact coefficient functions.

[FourStrandKernelCandidates.lean](../Proofs/FourStrandKernelCandidates.lean)
proves that insertion preserves knothood and, under the kernel
condition, the Jones coefficient function. The default base word
`σ₁σ₂σ₃` has knot closure and unit Jones coefficients. A proof that
its insertion is Markov nontrivial supplies the remaining hypothesis
for the counterexample criterion. The same criterion accepts any
four-strand base word already certified to be a unit-Jones knot.

## The finite test

Each matrix entry for a signed word of length `L` is supported at
exponents between `−L` and `L` in the variable `t`. A single
generator changes any term's exponent by at most one. After multiplying
by `t^L`, an entry of the difference from the identity is a polynomial
of degree at most `2L`. The finite checker uses the three basis columns
at the `2L+1` parameters `1, …, 2L+1`. Its implementation stores the
three entries of a column after each crossing. Its theorem proves
equivalence with trivial Burau action at all nonzero rational
parameters.

[BigelowSpecializationExample.lean](../Proofs/BigelowSpecializationExample.lean)
transcribes the published length-106 commutator. Lean verifies the
identity at `t = 2` and `t = 1/2`, and computes the first matrix
entry at `t = 3` as `−247922164830679/43046721`. The finite test
rejects this word. A kernel witness that passes the finite test and
gives a nontrivial insertion is still needed for a counterexample.
