# Laurent coefficients of five-strand power traces

For either of the two nontrivial Jones trace blocks on five strands,
write `P` for the integer Laurent trace of `w^n`. Lean proves that `n`
divides `e · [t^e]P` for every integer degree `e` and positive `n`.
The coefficient result is `Jones.TL₅.power_dvd_eulerTraceCoefficients`.

The proof uses the ring of integer Laurent polynomials represented as
functions on the nonzero rationals. Equal functions have equal
coefficients by exact rational separation. In that ring the first
jet of a monomial is `(t^e, e t^e)`, so the slope of a polynomial is
its Euler derivative. Cyclicity makes the trace slope of a matrix
power `n` times another element of the same integer Laurent ring.
Taking coefficients preserves this integer factor.

## Consequence for full twists of powers

Suppose a five-strand word of the form `Δ^(2m) w^n` closes to a knot
with unit Jones polynomial, and `d > 1` is a divisor of `n` coprime to
six. The writhe is either `4` or `-4`, and `5m` modulo `d` is the
writhe divided by four.

The earlier second-derivative constraint gives
`d ∣ 6 - 150m²`, so `d ∣ (5m-1)(5m+1)`.
For any nontrivial divisor of `d` dividing `5m-s` with `s = ±1`,
consider the coefficient at `e = -2s` in the shifted Jones equation.
The two reduced Burau terms have degrees `e-5m+1` and `e-5m-1` in the
untwisted trace. Modulo the divisor they are congruent to `-3s+1` and
`-3s-1`. For the one-through term, five times its untwisted degree
`e-8m` is congruent to `-18s`. Each multiplier is coprime to the
divisor. The Euler coefficient result therefore makes all three
trace coefficients divisible by that divisor. The constant Laurent
part has coefficient one at `e`, so the Jones monomial must occur
there. This gives writhe `4s`. Factors belonging to both signs
would force incompatible writhes, leaving `d ∣ 5m-s` for the same sign.

The commutative Laurent ring, coefficient identity and two writhe
theorems passed separate Lean 4.36.0 kernel replays. Their main
declarations use only the permitted axioms. The proofs use no braid
enumeration.
