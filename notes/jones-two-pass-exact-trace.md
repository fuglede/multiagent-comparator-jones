# Exact trace for two increasing braid passes

The trace proof uses the circle-count relations for a squared cap
and for adjacent caps (E_i E_{i-1} E_i). A square adds a circle.
The adjacent sandwich has the same count as the single outer
cap. The proof checks the local smoothing blocks and embeds them
in arbitrary word contexts. [Cap relations](../Proofs/TemperleyLiebCaps.lean)

Eliminate the largest gap from two increasing smoothing passes.
Two vertical rows leave a free strand, and one cap uses that
strand. Two caps commute past the distant rows. The last row
of the shorter second pass is then forced vertical, and its
original smoothing determines whether a circle is added.
[Circle counts](../Proofs/TwoPassCircles.lean)

Let (F) be the smaller full weighted sum and (T) the smaller
sum with the last row of the second pass forced vertical at
weight one. Let (a,b) and (c,d) be the new vertical and cap
weights in the two passes, and let (delta) be the loop value.
The new pair is
[
  left((acdelta+bc+ad)F+bdhT, (adelta+b)Fight).
]
Here (h=delta v+u) for the previous second-pass vertical
and cap weights (v,u). At the first gap (h=delta), and
at zero gaps both traces are one. Lean proves the recurrence
and identifies the normalized evaluation with evaluation of
the reference Laurent polynomial. Its number of rational
arithmetic operations grows linearly in the number of gaps.
[Trace recurrence](../Proofs/TwoPassTraceRecurrence.lean) ·
[Normalization](../Proofs/TwoPassJonesEvaluation.lean)

At (A=2), the exact trace rejects 56 of the 64 profiles.
The remaining eight have equal outer signs and one of the
four middle crossings has the opposite sign. For each of
these, the recurrence gives the unnormalized trace (A^{6s}),
where (s) is the common outer sign interpreted as (+1)
or (-1). Their writhe is (2s). Laurent separation turns
the symbolic rational identity into coefficient equality.
The separation module is taken verbatim from commit `86a4e30`
on the four-strand kernel candidates proposal. Its evaluation
helper is now public for that reuse.
[Exact pruning](../Proofs/SevenStrandTracePruning.lean) ·
[Unit profiles](../Proofs/SevenStrandUnitProfiles.lean)

Cycling swaps the two passes. Mirroring flips all signs.
Simultaneous reversal of row order and gap order preserves
the Markov relation by sending a right stabilization to
a left stabilization and a cycle. These transformations
reduce the unknot questions to the following word, with
zero-based indices and displayed signs.

```text
0+ 1- 2+ 3+ 4- 5+  0+ 1- 2+ 3- 4- 5+
```

Lean proves the closure is a knot with unit Jones coefficients
and gives the same unknot status for the other seven profiles.
A short search for width reduction on a conjugation-expanded
representative, with six steps allowing at most two
length-preserving edits, found no certificate. The selected
word still needs a Markov decision.
[Candidate reduction](../Proofs/SevenStrandCandidateSymmetry.lean)
