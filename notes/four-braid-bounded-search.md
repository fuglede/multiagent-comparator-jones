# Exact search of short four-strand braids

The search enumerates all words of lengths zero through five over
`1, -1, 2, -2, 3, -3`. These signed one-based generator indices are listed
in row order. The count includes unreduced words and words with the same
closure. Each closure must pass the single-cycle test for the braid
permutation.

The pruned run evaluates the exact sparse Jones polynomial only on knot
words whose first crossing is positive. Negating all crossing signs
preserves the closure permutation and sends the coefficient at exponent
`e` to the coefficient at `-e`. Each retained word therefore contributes
itself and its mirror. The empty word has four components and is excluded
by the knot test. Lean proves that `wordsThrough` enumerates the whole
bounded family and that `mem_pruned_iff` and `mem_unpruned` identify
candidate membership with the length, exact coefficient, and knot
conditions for every bound.

| Maximum length | Words | Knot words | Unit Jones | Markov certificates | Unresolved |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 259 | 48 | 48 | 48 | 0 |
| 5 | 9,331 | 2,608 | 1,968 | 1,968 | 0 |

Through length three, the unpruned run evaluated the Jones polynomial
of every word before the knot test. The script checked that the two
candidate lists have equal length and the same words in both directions.

The [candidate and trace file](four-braid-bounded-search-candidates.txt)
records each exact word and the successive braids as pairs of strand
count and signed word. The search tries cyclic permutations, adjacent
inverse cancellations, and right Markov destabilizations. It also
allows up to two length-preserving Artin rewrites along each branch.
Lean derives the signed commutations and braid relations from the
defining moves. A successful search has type
`Option (BraidReduction.Certificate b)` and carries a proof of
`IsUnknot b`. The table records the results of executing the bounded
search in Lean.

```sh
lake build
lake env lean --run scripts/search-four-braids.lean 3
lake env lean --run scripts/search-four-braids.lean
```
