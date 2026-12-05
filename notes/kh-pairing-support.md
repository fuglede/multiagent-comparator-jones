# Quantum parity and the signed pairing decomposition

Every enhanced resolution of a knot has even reduced quantum degree.
The oriented-resolution parity theorem gives the sum of the grading
shift and the free-circle count modulo two. The label degree has the
same parity as the free-circle count. Ordinary elimination retains a
subset of the input degrees, so the parity applies to the surviving
basis, the quantum endpoints of its pairs, and the canonical survivor.

Orient the pairs by their source homological signs. The weighted
balance shows that the survivor is reachable from zero. Truncate a
reachability walk when it would reuse a pair to obtain a trail, and
erase its selected occurrences from the list. The weighted sum of the
trail telescopes, leaving zero balance on the remaining pairs. Choose
any remaining edge and extract a return trail after removing that
edge. Repeating this step yields nonempty closed walks. The list
permutation records all repeated pairs with their original multiplicity.

At rank five the two pairs must both belong to the trail when the
survivor is nonzero. A nonempty closed walk needs at least two edges
and the trail then needs at least one. If the canonical degree is
two or minus two, the signed increases cannot have the same sign
because each increase is at least two. The two gaps therefore differ
by exactly two.

The proof uses the current `QuantumPair` and `canonicalClassAbove`
interfaces. The local port was checked on the independently approved
Euler-balance tip. All four new or revised modules compiled with Lean
4.36.0 and passed separate `leanchecker` replays. The parity,
decomposition, and rank-five theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.
