# Jones detection on two strands

For a smoothing with no cap and cup, the two vertical paths close to
two circles. Otherwise the top and bottom pairs close to one circle and
each cap and cup after the first contributes one interior circle.
`Jones.TwoStrand.smoothing_componentCount` proves this for the actual
partition fold in `Statement.lean`. It discards vertices of processed
interior rows while preserving all component slots and incidence with the
remaining edges.

Write `J_w(e)` for the coefficient of `A^e` and `W(w)` for the writhe.
If a crossing of sign `s ∈ {1, -1}` is prepended, the ordinary bracket
trace has the vertical term and the term given by closing with one extra
cap and cup. The latter trace has `k` loop factors for a state which
already has `k` caps and cups. The loop recursion cancels one term of
the vertical contribution, leaving a shift by `3s` and a sign change.
It follows that the capped trace is a single signed monomial for every
word. In the writhe normalization of the statement this gives

```text
J_(s w)(e) = -J_w(e + 2s) - oneCoefficient(e + 6 W(w) + 4s).
```

This is `Jones.TwoStrand.jonesCoefficient_cons`. Applying it twice with
opposite signs shows that free cancellation preserves the coefficients.
The Lean normal form proof preserves writhe and coefficients and
constructs the Artin moves in any prefix context.

The empty word on two strands has coefficient `-1` at `A²`.
The positive unit power has polynomial 1, and its mirror has the same
polynomial. For every positive power of length `m ≥ 2` the coefficient
at `A^(2 - 6m)` is `-1`. The recurrence proves this by induction using
vanishing below that exponent in the preceding word. For a negative
power the exponents are reversed. Both surviving unit powers are single
stabilizations of the one-strand empty braid.

The result `Jones.TwoStrand.detectsUnknot_of_gaps_le_one` needs only the
Jones polynomial hypothesis and the strand bound. The proof covers all
word lengths through induction.
