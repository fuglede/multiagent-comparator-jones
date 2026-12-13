# Full twists of five-strand powers

Let `w` be a five-strand word, `n` a positive power exponent, and `m`
an integral full-twist count. Suppose the closure of the full-twisted
power `Δ^(2m) w^n` is a knot and has Jones polynomial one. Lean proves
that `|m|` and `n` are coprime and that `n` divides `6 - 150m²`.

For coprimality, the signed full twist is central in the fixed-width
Artin quotient. If `n = d k` and `m = d a`, the word is Artin-equivalent
to the `d`th power of `Δ^(2a) w^k`. For `d > 1` this contradicts the
five-strand proper-power exclusion, transported by Markov equivalence.

For divisibility, use the normalized Laurent trace formula and take the
second derivative at `t = 1`. The full twist multiplies the reduced Burau
and one-through traces by `t^(5m)` and `t^(8m)`. Their values at one are
`-1` and `0`, respectively. The positive-order derivatives of the
untwisted power traces are divisible by `n`, leaving `6 - 50m² + 10m`
on the left modulo `n`. The monomial on the right has exponent
`-n writhe(w)/2 - 10m`, so its second derivative is congruent to
`100m² + 10m`. Subtraction gives the claimed integer divisibility.

The main declarations in `Proofs/FiveStrandTwistedProperPowers.lean` were
compiled and kernel replayed with Lean 4.36.0. Their axiom dependencies
are limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Large exponents

The [Wronskian argument](five-strand-wronskian.md) gives a
uniform reduction for \(n>150\), with no restriction on \(m\).
Unit Jones then holds exactly when the fifth power of the
twisted braid agrees with one signed full twist in both
nontrivial Jones blocks.
