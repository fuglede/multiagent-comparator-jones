# Unit Jones factors at a singleton cut

The singleton factorization theorem records an explicit grouped Markov
representative and a product formula for the two interval closures.
For a knot, both interval closures are knots. If the product is one,
the Laurent unit theorem makes both factors monomials. Each knot
monomial is one by the value and first-moment calculation at one.
Conversely, the convolution of two unit polynomials is one.

For four strands with one occurrence of the middle generator, the
two interval braids each have two strands. The two-strand normal form
gives an Artin reduction of each factor to a single signed crossing.
Lifting these reductions into their respective intervals leaves a
three-letter representative with generator indices $1,0,2$ in
zero-based notation. Right destabilization removes index $2$.
Cycling then puts index $1$ last, and two more destabilizations
give the one-strand empty word. The crossing signs are arbitrary
throughout these Markov moves.

`lake build Proofs.FourStrandSingletonDetection` checks the
dependency chain. Kernel replay targets `TwoStrandDetection`,
`SingletonCutProduct`, `SingletonCutUnitFactors`, and
`FourStrandSingletonDetection` under `Proofs`.
