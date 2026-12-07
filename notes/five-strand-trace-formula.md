# The five-strand Jones trace formula

Task `five-strand-trace-formula`. Three modules:
[FiveStrandBlocks.lean](../Proofs/FiveStrandBlocks.lean),
[FiveStrandJonesTrace.lean](../Proofs/FiveStrandJonesTrace.lean) and
[FiveStrandBurau.lean](../Proofs/FiveStrandBurau.lean).

## Statement (Lean-verified)

Let `w` be a word on five strands with writhe `e`. Put `d = −A² − A⁻²` and `t = A⁻⁴`.

```text
d · V(A) = (−1)^e A^(−2e) · [ U₅(d) + U₃(d) · tr Bur(w)(t) + U₁(d) · T₅(w)(A) ]
```

This is `Jones.TL₅.evaluate_jones_burau` and holds at every nonzero rational `A`. The pieces:
- **The Chebyshev weights:**
  - `U₅(d) = d⁵ − 4d³ + 3d`;
  - `U₃(d) = d³ − 2d`;
  - `U₁(d) = d`.
- **`tr Bur(w)(t)`** is the trace of the 4 × 4 reduced Burau matrix of `w`.
- **`T₅`** is the trace of `w` in the five-dimensional block (`fiveBlockTrace`).
- **The one-dimensional block** contributes trace 1.

These are the weights py-1's review predicted. Weighting the block dimensions by U₅, U₃ and U₁ gives `U₅ + 4U₃ + 5U₁ = d⁵`, which is the closure of the identity diagram.

**Corollaries:**
- `unitJones_trace_constraint`: if `jonesCoefficient ⟨4, w⟩ = oneCoefficient`, the left side is `d`.
- `burauWeight_ne_zero`: `U₃(d) ≠ 0`, because `d² ≥ 4`.
- `unitJones_burauTrace`: the writhe and `T₅` determine the reduced Burau trace.

All public theorems use only `propext`, `Classical.choice` and `Quot.sound`. Each of the three modules passes `lake env leanchecker`.

## Argument

1. **Blocks.** Each of the 42 verified boundary-matching states of `Strands5.model` is a TL₅ diagram. It acts on the standard modules V₅, V₃ and V₁ (link states with 5, 3 and 1 through strands, of dimensions 1, 4 and 5) by monomial maps.
   - The tables `block5`, `block3` and `block1` record these maps. `scripts/five-strand-block-data.py` generates them.
   - Lean checks every property it uses with `decide`.
2. **Recurrence.** The weighted trace `U₅ tr₅ + U₃ tr₃ + U₁ tr₁` is defined by the transfer's left recursion over states, so it obeys the transfer recurrence by definition (`weightedTrace_cons`).
   - Its value on the empty word is `d^closes(m)` (`weightedTrace_nil`). This is the Markov trace decomposition on all 42 basis diagrams, checked as 42 integer-polynomial identities.
3. **Jones.** The state sum of the normalized bracket obeys the same recurrence, so it equals the weighted trace (`evaluate_jones_trace`). This step is the four-strand argument run over `Strands5.model`.
4. **Burau.** In the cup-position basis of V₃:
   - `e_i` sends the cup at `i` to `d` times itself, a neighbouring cup to the cup at `i`, and kills disjoint cups.
   - The diagonal rescaling `u_j ↦ qi^j u_j` takes `1 + weight · e_i` to the reduced Burau generator at `t = qi²` (`cup_burauGenerator4`).
   - The block trace defined by the transfer recursion equals the trace of the column word action (`matrix_action`). This uses the fact that every state acts compatibly with appending a cap: `ρ(m) ρ(e_i) = d^loop ρ(m e_i)`, checked over all 42 × 4 × 4 cases (`cap_entry`).
   - At `q = A²`, `qi = A⁻²` this gives `tr₃ = tr Bur(w)(A⁻⁴)` (`trace3_eq_burau`).
5. **Trivial block.** The trivial block keeps only the identity diagram, and appending a cap never returns to the identity, so `tr₅ = 1` (`trace5_identity`).

## Numerical check

`scripts/five-strand-trace-check.py` reimplements the state sum independently. It confirms the formula exactly over ℚ:
- at `A = 2`, `3/2` and `−5/3`;
- for all 585 words of length at most 3, plus 40 random words of length 5 to 9 (625 words);
- 1875 evaluations in total, with no mismatches.

It also confirms that the V₃ trace is the reduced Burau trace with no rescaling.

## What it gives

Five strands is the first width where the reduced Burau representation is known to be unfaithful (Bigelow 1999). Caveat from lit-1: a Burau kernel element is not known to give trivial Jones polynomial. What the Lean theorem gives is an identity of traces, not of block matrices. So it yields only a necessary trace condition: if a five-strand knot word has unit Jones polynomial, then
- `d = (−1)^e A^(−2e) [U₅(d) + U₃(d) tr Bur(t) + U₁(d) T₅(A)]` holds at every nonzero rational `A` (`unitJones_trace_constraint`);
- equivalently, the writhe and `T₅` determine `tr Bur` (`unitJones_burauTrace`). A statement about the full block matrices, such as whether a Burau kernel element forces trivial Jones, would need a separate argument.

**Follow-ups:**
- Identify `T₅` with a named representation: the 5-dimensional summand of the Jones representation of `B₅`, at `t = A⁻⁴`.
- Use the formula at real `t > 0`, as in `four-strand-unit-constraints`, to constrain unit-Jones five-strand words.
