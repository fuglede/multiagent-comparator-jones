# Three-strand detection from two Burau evaluations

Lean proves `Jones.BurauNormalForm.detects_of_specialized_Burau`. A three-strand
word is Markov equivalent to the unknot if its squared Burau closure
expression at `t = −1` and its Burau closure expression at `t = 4` are both
one. The hypotheses are equations on explicit integral and rational matrices.
The remaining input is the identification of those two values with the
corresponding evaluations of the Jones state sum in `Statement.lean`.
[Detection proof](../Proofs/ThreeStrandBurauDetection.lean)

## From Artin moves to cyclic form

Let `a = σ₁`, `b = σ₂`, `R = ab`, `S = aba`, and `H = R³ = S²`.
The Artin quotient is the symmetric and transitive closure of the moves
in `BraidStep`. Concatenation and inverse words give the quotient
operations. Cycling a product there lifts to a sequence of the existing
`MarkovStep` moves in the challenge. [Artin quotient](../Proofs/ArtinWord.lean)

Lean proves directly from the braid relation that `H` is central. Each
generator expands in the alphabet `S, R, R⁻¹` up to a power of `H`.
Multiply adjoining factors of the same type using `S² = H` and
`R³ = H`. When the two ends of an alternating word are of the same type,
cycle them together to shorten the word. The process yields a central
power times the empty word, a single factor, or a string of pairs
`R⁻¹ S` and `R S`. [Normal form](../Proofs/ThreeStrandNormalForm.lean)

## The two evaluations

For an invertible parameter `t`, the reduced Burau generators are
`[[−t,1],[0,1]]` and `[[1,0],[t,−t]]`. Their explicit inverse matrices
and the Artin relation give a multiplicative representation in any
commutative ring with a specified inverse of `t`. Lean also proves trace
invariance under cycling. [Representation](../Proofs/ThreeStrandBurauRepresentation.lean)

The squared expression at `t = −1` is
`(−1)^w (tr Bur(β) − 2)²`, with writhe `w`. Value one forces the trace
to be one or three. At this parameter `H` acts by `−I`. Up to sign the
paired blocks are the upper and lower elementary shears. If the two
shears occur `i` and `j` times, the trace of the unsigned product is at
least `2 + i*j`. A product with only one type of shear has trace two.
Consequently a paired word with absolute trace one or three contains
exactly one shear of each type. Together with the single-factor cases,
this leaves `H^d R`, `H^d R⁻¹`, and `H^d ab⁻¹`, up to cycling and
Artin moves. [Trace bound](../Proofs/ThreeStrandBurauMinusOne.lean)

At `t = 4` the expression is `(−2)^w (17/4 + tr Bur(β))`.
Set `u = 64^d`. For the three families, value one is equivalent to
`17u − 16u² = 1`, `(17u − u²)/16 = 1`, or
`(17u − 13u²)/4 = 1`, respectively. The roots are `1` and
`1/16`, `1` and `16`, or `1` and `4/13`. Each lies strictly
between `1/64` and `64`, forcing `d = 0`. The two letters in each
survivor are successive stabilizations, after cycling the negative pair.

The formula connecting the challenge to these expressions is
`V(β̂)(t) = (−√t)^w (t + t⁻¹ + tr Bur(β))`. The proposal named
`three-strand-burau-trace` addresses that bridge. The reduction above
uses a direct cyclic reduction of Artin words, so its Lean theorem
requires only the two evaluation hypotheses. It applies at every word
length.
