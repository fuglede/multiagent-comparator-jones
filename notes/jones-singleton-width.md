# Width reduction at singleton generators

Write (m) for the crossing count and (n) for the number of gaps,
one less than the number of strands. If a generator occurs once,
cyclically move that crossing to the end and group the remaining
word into its two generator intervals. The signed Markov construction
replaces this word by the overlapping product of the two interval
words. The product uses one fewer gap, and the two words together
account for all (m-1) remaining crossings.
[Singleton collapse](../Proofs/SingletonWidthReduction.lean) ·
[Signed Markov construction](../Proofs/SingletonCutMarkov.lean)

Repeated collapse terminates because each step decreases (n), and
each step preserves the crossing excess (m-n). The value of the
Jones polynomial at one certifies that a Markov-equivalent
representative of a knot is a knot. Every gap of such a representative
occurs, so when the process stops, each generator occurs at least
twice. If there are (k) gaps left, then the new length is (m-n+k)
and is at least (2k). Hence (kle m-n).
[Multiplicity bound](../Proofs/GeneratorRepetition.lean) ·
[Value at one](../Proofs/JonesValueAtOne.lean)

If (m-nle 4), the remaining braid has at most five strands.
Braid permutation parity restricts a four-strand representative
above the three-strand detection range to seven crossings. One
generator occurs three times and the other two occur twice.
A five-strand representative has eight crossings and every generator
occurs twice. The verified three-strand result and Markov invariance
make detection at excess at most four equivalent to detection for
these two finite families. Their detection remains an open step.
[Four-excess equivalence](../Proofs/NearFourExcess.lean) ·
[Three-strand detection](../Proofs/ThreeStrandBurauSpecialization.lean)
