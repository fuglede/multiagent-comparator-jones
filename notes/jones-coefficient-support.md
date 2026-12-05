# A finite unit-Jones test

A bracket state supplies its raw exponent `s` and loop count
`m = componentCount rows − 1`. Its center after writhe normalization
is `c = s − 3w`. The two terms of the loop recursion shift the possible
exponents by `+2` and `−2`, so induction gives support in
`[−2m, 2m]`. After shifting, the state's contribution is zero outside
`[c − 2m, c + 2m]`.

[The Lean module](../Proofs/JonesCoefficientSupport.lean) takes the
minimum of the shifted lower endpoints and zero, and the maximum of
the shifted upper endpoints and zero. The resulting
`Jones.CoefficientSupport.exponentInterval` bounds all coefficients
of the full sum. Keeping zero in the interval lets the unit-polynomial
test treat the constant term uniformly even when a braid's bracket
support lies away from it.

The executable `Jones.CoefficientSupport.checkUnitJones` computes the
writhe and state terms once, then checks every integer exponent in the
interval. The theorem `checkUnitJones_eq_true_iff` identifies success
with `jonesCoefficient b = oneCoefficient` for every braid in the
statement's model. The checked examples accept the empty one-strand
braid and its positive and negative stabilizations, and reject both
trefoil signs.

The two-sided interval uses the state exponents and loop counts before
coefficient cancellation. Its construction enumerates all bracket
states, so short braids are the intended computational use.
