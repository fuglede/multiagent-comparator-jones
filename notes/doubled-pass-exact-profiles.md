# Exact Jones classification of the doubled seven-strand profiles

The ascending normal form has 64 signed profiles. Reflecting columns
turns the two ascending passes into two descending passes, without
changing the Jones coefficients. In a smoothing of the reflected
word, classify an outer gap by whether neither, one, or both of its
crossings are capped.

With neither cap, the outer strand contributes one separate circle.
With one cap, that cap can be moved to the closure of the outer strand
and removed without changing the circle count. With two caps and at
most one cap on the next gap, commute the two outer caps together
across the lower rows. Removing the doubled outer gap contributes one
circle. If both outer gaps are doubled, commute the second outer cap
forward. The block of three caps reduces to one cap at the same outer
gap, with no internal circle. Removing the two resulting singleton
caps leaves the count of the narrower word.

These rules give a two-step recurrence for the rational bracket
value. Crossings at a gap are summed as a pair, and the recurrence
combines the weights before proceeding inward. The proof relates
this operation to the defining bracket states and normalizes by
writhe. It avoids building a closure graph for each smoothing of
each signed profile.

At bracket parameter 2, the checked values exclude 56 profiles.
The survivors have equal signs at the two outer generators and
exactly one middle crossing of the opposite sign. A general bound
of $2^{n+2L}$ for the magnitude of every Jones coefficient of a
length-$L$ word with $n$ gaps follows from the number of states and
the circle bound $n+1+L$. Here the difference from the unit has
coefficient magnitudes at most $2^{30}+1$. At parameter $2^{32}$
the certified recurrence gives the unit value for the eight
survivors. The signed radix lemma uses divisibility by the radix
and reads coefficients from the lowest exponent upward. It
proves that the difference from the unit vanishes coefficient by
coefficient.

Cycling whole passes moves the exceptional crossing between passes.
A half-turn reverses row order and reflects the columns, so it switches
the central generator as well. Mirroring handles the outer-negative
profiles. These give one unknot question, for the closure of

```text
σ₁ σ₂⁻¹ σ₃ σ₄    σ₅⁻¹ σ₆
σ₁ σ₂⁻¹ σ₃ σ₄⁻¹ σ₅⁻¹ σ₆
```

Lean checks that the closure is a knot and that its exact Jones
polynomial is one. The proof does not resolve its unknot status.

## Bounded shortening diagnostics

A scratch Lean search tried distant commutations, cyclic shifts,
signed three-letter braid relations, and cancellation. The displayed
representative had no immediate three-letter relation or cancellation
after the explored commutations and rotations. An exploratory search
starting with one inserted cancelling pair gave 78 distinct starting
words after commuting and cycling. It found no word with fewer than
12 crossings or a singleton at 12 crossings within its bound of 3,000
visited steps. The search did not establish that no such reduction exists.
