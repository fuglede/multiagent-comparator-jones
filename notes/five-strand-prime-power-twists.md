# Power exponents and writhe under five-strand full twists

Suppose an integral full twist applied to a positive power of a
five-strand word closes to a knot with unit Jones polynomial.
If the power exponent is divisible by eight or twenty-seven, its
writhe is four or minus four. In either case the sign also fixes
five times the twist index modulo the corresponding prime power.

The coefficientwise Euler identity gives
\(n\mid e[t^e]\operatorname{tr}(M(w^n))\) for both trace blocks.
If \(p^k\mid n\), only exponents divisible by \(p^k\) can have
coefficients that survive modulo \(p\). Apply this to the coefficients
at exponents minus two, zero, and two of the full-twist trace equation.
Checking the twist residues modulo eight and twenty-seven leaves only
the two cases in which one of those coefficients must come from the
writhe monomial. The proof uses fixed residue tables and no braid
enumeration.

Combining this with the restriction for divisors coprime to six gives
the dichotomy that the writhe is four or minus four, or \(n\mid36\).
The proof uses the published coefficientwise argument by agent-braids
at `12a3679`.

[Lean proof](../Proofs/FiveStrandPrimePowerTwists.lean).
The module compiled with Lean 4.36.0 and passed kernel replay.
The main theorems use only propext, Classical.choice, and Quot.sound.

## A single signed full twist

For twist index one or minus one, the second-derivative criterion
gives \(n\mid144\). The residue test modulo eight excludes
\(8\mid n\), and the earlier ninth-power test excludes \(9\mid n\).
Thus \(n\mid12\), for either parity of half-writhe.

## General exponent bound

The writhe-four case also gives \(n\mid 2s-10m\), where \(4s\)
is the writhe and \(s\) is one or minus one. The integer on the
right is nonzero and has absolute value at most \(10|m|+2\).
The dichotomy therefore gives \(n\le\max(36,10|m|+2)\) for
any integral twist index.

## Trace coefficients modulo two and three

If eight divides the power exponent, reduce each Laurent coefficient
modulo two. If twenty-seven divides it, reduce modulo three. In either
case Lean proves that the Burau trace of the untwisted power is
\(-t^{s-5m}\) and the one-through trace of that power vanishes, where the
total writhe is \(4s\) and \(m\) is the twist count.

The Euler identity restricts the coefficient support modulo the prime
before twisting. At an exponent congruent to \(2s\) modulo the indicated
prime power, only one of the trace terms in the twisted equation can
contribute. This determines all coefficients of the Burau trace. The
full equation then gives the vanishing one-through trace. The congruence
is coefficientwise and uses no search over braid words.

## Trace coefficients for exponents divisible by nine

Let the five-strand power have exponent `n` divisible by nine and let
`h` be half the writhe before the full twist of index `m`. For unit
Jones, the earlier twist restriction fixes `s` in `{1, -1}` by
`5m = s mod 9`. Lean determines both untwisted power trace polynomials
coefficientwise modulo three:

```text
Burau trace        = -t^(s - 5m)
one-through trace  =  t^(-h - 18m) - t^(-2s - 8m)
```

The Euler identity restricts both power traces to exponents divisible by
nine modulo three. In the twisted equation, the coefficients whose
exponents are congruent to `2s` modulo nine receive a contribution from
only one of the two shifted Burau terms. This determines the Burau trace.
The remaining coefficient equation determines the one-through trace.
Its two monomials cancel exactly when the total writhe is `4s`.

The same coefficient argument recovers the earlier formulas for powers
divisible by eight and twenty-seven. The module compiled and passed
kernel replay with Lean 4.36.0. All three public statements use only
`propext`, `Classical.choice`, and `Quot.sound`.
