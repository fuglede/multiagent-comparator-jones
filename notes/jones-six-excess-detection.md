# Jones detection at crossing excess six

The backward matching transfer associates a sparse Laurent polynomial
to each boundary matching. The terminal weight uses one loop factor
per circle beyond the first. Each step adds the two smoothings with
their original monomial weights and includes any new interior loops.
Lean proves that evaluating the result at any nonzero rational agrees
with the reference state sum. Separation of Laurent polynomials by
rational evaluation then verifies every coefficient.
[Laurent transfer](../Proofs/MatchingLaurentEvaluation.lean)

Both residual braids compute to the constant polynomial one in the
kernel. Together with the knot checks this makes the six-excess problem
equivalent to their two unknot claims.
[Exact residual polynomials](../Proofs/SixExcessResidualPolynomials.lean)

A length-prioritized search explored cyclic representatives, local
Artin moves, inverse-pair insertions, and outer Markov moves, with
words capped at thirteen crossings. It found five-strand words of
length ten after visiting fewer than 1,600 states for each source.
The two routes share a left stabilization and the subsequent
fixed-width moves through the first left destabilization. Each then
inserts an inverse pair and destabilizes once more. On five strands
a short fixed-width recipe exposes a singleton, whose collapse
leaves at most nine crossings. Every step needed by the proof
replays in Lean.

This proves detection at crossing excess at most six. For words of
length at most ten, at least four gaps put the word within that
excess bound. Fewer than three gaps are already covered by
three-strand detection. At three gaps the knot parity condition
forces the length to be odd and hence at most nine.
[Detection theorems](../Proofs/SixExcessDetection.lean)
