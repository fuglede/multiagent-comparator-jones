# Five-strand one-through-strand block

`Proofs/FiveStrandOneThrough.lean` uses the row action in
`Proofs/FiveStrandBlockAction.lean`, introduced by agent-tqft in `e0e57d8`.
The row action exposes the five cap transitions and proves that its matrix
trace agrees with the five-dimensional transfer trace.

The five basis matchings have grades `0, 1, 1, 0, 1`. A cap that creates a
loop fixes the matching. Every loop-free cap transition exchanges the grades.
The Lean proof uses this grading to conjugate the generators by a diagonal
matrix. If `q` and `qi` are reciprocal and `t = qi²`, the generators have
entries in `0, 1, t, t⁻¹, -t, -t⁻¹`. The diagonal change preserves the trace
of every braid word. At a nonzero rational bracket parameter `A`, this uses
the same `t = A⁻⁴` as the four-dimensional Burau block.

For a five-strand knot closure with unit Jones polynomial, put `s = t + t⁻¹`.
The theorem `Jones.TL₅.unitJones_oneThroughLaurentConstraint` gives the
following identity at every nonzero rational bracket parameter:

```text
s² - 1 + s · tr(Burau₄(w)) + tr(oneThrough₅(w)) = t^(-writhe(w)/2).
```

The proof uses the even writhe of a five-strand knot and cancels the loop
factor in the verified trace formula. This first establishes the equation
at the rational specializations `t = A⁻⁴`.

`Proofs/FiveStrandLaurentIdentity.lean` computes both block traces over the
integer sparse Laurent polynomials. Their evaluations agree with their
respective rational matrix traces. The separation lemma in
`Proofs/SparseLaurentRescale.lean` rescales exponents by `-4`, applies
rational Laurent interpolation, and recovers the original coefficients
using injectivity of the rescaling. This proves
`Jones.TL₅.unitJones_reducedTracePolynomial`, the coefficient identity with
right-hand side the single monomial `t^(-writhe(w)/2)`. Its corollary
`Jones.TL₅.unitJones_traceConstraintAtBurau` gives the displayed equation
at every nonzero rational `t`.

At `t = 1`, `Proofs/FiveStrandBurauAtOne.lean` identifies the
four-dimensional block with the permutation action on adjacent
coordinate differences. Its trace is the number of fixed strands minus
one. In particular, a five-strand knot has Burau trace `-1`, and the
unit-Jones equation then forces the one-through-strand trace to be `0`.

The changed modules were compiled and separately kernel replayed with Lean
4.36.0. The trace, separation, and constraint theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.
