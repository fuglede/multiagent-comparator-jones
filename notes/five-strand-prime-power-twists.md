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
