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
factor in the verified trace formula. This establishes the equation at the
rational specializations `t = A⁻⁴` and supplies explicit Laurent generator
rows for further work on the coefficient identity.

The changed modules were compiled and separately kernel replayed with Lean
4.36.0. The trace and constraint theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.
