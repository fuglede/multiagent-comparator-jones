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

## Odd half-writhe

When the writhe of the twisted word divided by two is odd, the power
exponent `n` divides nine. To see the extra restriction, use the
first two Laurent moments at `t = -1`. Set `z` to the reduced Burau
trace of the untwisted power at `-1`, multiplied by `(-1)^m`, and
set `y` to the one-through trace at `-1`. The constant term gives
`y = 2z - 4`. The first moment and the coprimality theorem give
`n ∣ 6(z - 7)`. The second moment gives
`n ∣ 8 - (2 + 50m²)z + 64m²y + 100m²`.
Eliminating `z` using these conditions and `n ∣ 6 - 150m²`
yields `n ∣ 144`. The odd half-writhe forces `n` odd, so `n ∣ 9`.

`Jones.TL₅.powerExponent_dvd_nine_of_unitJones_fullTwisted_power_odd_halfWrithe`
in `Proofs/FiveStrandReflectedTwistPowers.lean` passed kernel replay with
Lean 4.36.0 and uses only the permitted axioms.

## Ninth-power factors

If `9 ∣ n`, then `m` is congruent to `2` or `-2` modulo nine. In
characteristic three the trace of the cube of a matrix is the cube of
its trace. Applied twice to a word whose power exponent is a multiple of
nine, this gives ninth powers for both traces. The proof uses the ring
`F₃[u,v]/(u⁵,v⁵)` and sends `t` to `1+u+v`, a unit of order nine.
The ninth powers are constant in that ring. Reducing the trace equation
modulo nine in the exponents leaves a finite scalar equation, checked
in Lean for the nine twist residues and the three values of each
constant trace. Only residues `2` and `7` can satisfy the equation.

For a single positive or negative full twist with odd half-writhe,
combining this restriction with `n ∣ 9` gives `n ∣ 3`.
Both declarations in `Proofs/FiveStrandNinthPowerTwists.lean` passed
kernel replay with Lean 4.36.0 and use only the permitted axioms.
