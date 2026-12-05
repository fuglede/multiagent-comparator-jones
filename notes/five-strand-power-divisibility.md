# Five-strand unit-Jones powers

Lean proves that if the positive power `w^m` of a five-strand word closes
as a knot with normalized Jones polynomial one, then `m` divides six.
For a proper power this leaves the exponents `2`, `3`, and `6`.
The divisibility theorem is `Jones.TL₅.powerExponent_dvd_six_of_unitJones` in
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
### Squares and cubes

`Proofs/FiveStrandProperPowers.lean` excludes the remaining exponents.
Evaluate the Laurent equation at `t = 1+x` in
`(Z/pZ)[x]/(x⁵)`, using the truncated geometric series for `t⁻¹`.
For `p = 2` or `p = 3`, the trace of the `p`th matrix power equals
its trace raised to `p`. The checked identities are symbolic ring
identities in matrix sizes four and five.

For a square in characteristic two, the coefficient of `x³` on the
right is zero. On the left only the `s tr(Burau₄(w))²` term contributes
there. Since the trace at `x=0` is `-1`, its contribution is one.
For a cube in characteristic three the right side has zero coefficient
at `x⁴`. The contributions from `s² - 1` and
`s tr(Burau₄(w))³` are `2` and `-1`, respectively, and sum to one.
In both cases the one-through power trace contributes zero at the
selected degree. A sixth power is a square of a cube.

The theorem `Jones.TL₅.not_unitJones_of_proper_power` excludes every
five-strand proper power with knot closure from the unit-Jones class.
`Jones.TL₅.not_markov_proper_power_of_unitJones` transports this result
along the established Markov invariance of knot status and Jones coefficients.

The changed modules were elaborated and separately replayed with Lean
4.36.0. The specializations, trace and closure lemmas, and both
proper-power exclusion theorems use only the permitted axioms. The
proof uses no braid enumeration.
