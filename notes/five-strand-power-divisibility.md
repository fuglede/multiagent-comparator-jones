# Five-strand unit-Jones powers

Lean proves that if the positive power `w^m` of a five-strand word closes
as a knot with normalized Jones polynomial one, then `m` divides six.
For a proper power the remaining exponents are `2`, `3`, and `6`.
The theorem is `Jones.TL₅.powerExponent_dvd_six_of_unitJones` in
`Proofs/FiveStrandPowerDivisibility.lean`.

The integer Laurent trace equation can be specialized in any
commutative ring by evaluating each monomial at its chosen unit power.
The specialization at the second derivatives at `t = 1` uses the ring
of nested first jets from the four-strand power argument. Cyclicity of
matrix trace makes the second derivatives of both block traces on `w^m`
divisible by `m`. The closure of `w` is a knot because taking a power
preserves each original permutation cycle. Its writhe is even, so the
monomial on the right of the trace identity has exponent divisible by
`m`, and its second derivative is likewise divisible by `m`.

Write `s = t + t⁻¹`. On the left, the second derivative of `s² - 1` is
`8` at `t = 1`. The term `s tr(Burau₄(w^m))` contributes `-2` modulo
`m`, since `s′(1) = 0`, `s″(1) = 2`, and the reduced Burau trace of a
five-strand knot is `-1` at one. Thus `6` is divisible by `m`.
This rules out all other ordinary positive power exponents. The cases
`2`, `3`, and `6` remain open in this argument.

The changed modules were elaborated and separately replayed with Lean
4.36.0. The coefficient specialization, matrix power and closure lemmas,
and both power exponent theorems use only the permitted axioms. No search
or numerical sweep is needed for the result.
