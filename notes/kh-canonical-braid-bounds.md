# Canonical reduced filtration on knot braids

The braid has `n + 1` strand columns and `n` gaps. In the oriented
smoothing each row is vertical, and the closure edges stay in their
columns. The proof connects each vertex to its top endpoint, then
uses component uniqueness to identify the component list with the
columns. Therefore this resolution has exactly `n` free circle labels.
It is in homological degree zero and its enhanced states lie between
quantum degrees `writhe - n` and `writhe + n`.

The monomial representative of the canonical class comes from changing
basis on the isolated oriented idempotent state. Its support is in the
oriented resolution. The coefficient functional first changes basis
in the oriented resolution and then evaluates at the canonical state.
It is zero on any cochain supported above `writhe + n`. This gives the
upper bound for every representative of the same class.

If all signs are positive, the all-X state in the oriented resolution
has coefficient one in the canonical representative. It has degree
`writhe - n` and all boundaries are zero in homological degree zero.
Hence no change of representative can remove that coefficient.

If all signs are negative, the state with every unmarked label equal
to 1 and marked label equal to X has degree `writhe + n`. It is a cycle
because the monomial differential increases homological degree by one.
Its canonical coefficient is one by the tensor change-of-basis formula,
so it represents the canonical class.

## Verification

- Lean 4.36.0 targeted build of the braid bounds and challenge modules.
- Kernel replay of the braid bounds and the supporting basis and filtered
  reduction modules.
- Axiom audit of the canonical quantum interval and the exact positive
  and negative formulas. The declarations use only standard Lean axioms.
- Task registry lint and Git whitespace check.
