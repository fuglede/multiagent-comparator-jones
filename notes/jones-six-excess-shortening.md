# Two residual braids at crossing excess six

The integer transfer can test all signings of a single unsigned
order in one recursion. The vertical and cap subtotals for the suffix
are computed once at each node. A single traversal of the two lists
combines them with the positive and negative integer weights. Lean
proves that the resulting list is exactly the list obtained by
testing each signing separately.
[Batch evaluator](../Proofs/MatchingJonesEvaluation.lean)

A breadth-first diagnostic searched cyclic moves and local signed
Artin moves with up to 400 visited states per word. At each step it
could first expose crossings past distant generators. The verified
replayer checks the actual edits, independent of how the search
found them. The 46 five-strand and nine six-strand unsigned orders
use 87 and 19 distinct recipes, respectively. Lean checks the
pruning and recipe table together on each unsigned order.
[Five-strand checks](../Proofs/SixExcessShortening5.lean) ·
[Six-strand checks](../Proofs/SixExcessShortening6.lean)

A successful recipe reaches a word of length at most nine or
a singleton with crossing excess at most six. A singleton collapse
decreases the width and preserves excess. Lower excess is already
covered. At excess six the narrower braid contradicts the minimal
width carried through the unsigned and signed reductions.

The four exceptions form two pairs under word reversal, gap
reflection, and mirroring. The theorem reduces the six-excess
problem to proving that the closures of the following words are
unknots. Each entry is a signed one-based generator index.

- `1 1 -2 1 -3 -2 4 3 -5 4 -5`
- `1 1 -2 1 3 -2 4 -3 -5 4 -5`

Lean verifies that both closures are knots. Compiled evaluation of
the reference state sum returns the constant polynomial one for each.

Bounded searches with a single inverse-pair insertion or a single
stabilization followed by fixed-width moves did not find a
shortening route for either word.
[Residual reduction](../Proofs/SixExcessResidual.lean)
