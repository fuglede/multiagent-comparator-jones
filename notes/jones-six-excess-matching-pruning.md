# Integer Jones pruning at crossing excess six

Index each matching by the partners of its top and bottom endpoints.
Starting from the identity, appending one cap and cup either joins the
current partners or closes a loop. The five- and six-strand tables record
the reached matching and loop flag. The checker compares the first and
subsequent rows against the smoothing graph, then checks the component
counts upon closure. The boundary transfer theorem extends these local
checks to any number of rows.
[Table checker](../Proofs/MatchingTable.lean) ·
[Five strands](../Proofs/MatchingTable5.lean) ·
[Six strands](../Proofs/MatchingTable6.lean)

At bracket parameter \(A=2\), factor the vertical smoothing weight out
of each crossing. The residual loop weight is \(-17/4\). Scaling each
step by 16 gives the vertical weight 16 and cap weight 4 or 64 for a
positive or negative crossing. A closed interior loop changes those
cap weights to \(-17\) or \(-272\). On \(n+1\) strands, a matching
that closes to \(c\) circles receives the integer terminal weight
\((-17)^c4^{n+1-c}\). Reading backward from these terminal weights
uses two lookups per matching per crossing.

The remaining writhe factor equals \(16^\ell/D\) for a word of length \(\ell\),
where \(D\) is the product of \(-64\) for each positive crossing
and \(-4\) for each negative crossing. Thus unit Jones evaluation
is equivalent to the integer result \(-17\cdot4^n D\).
[Correctness theorem](../Proofs/MatchingJonesEvaluation.lean)

The checked six-excess reduction filters the prior signed cover with
this test. Compiled Lean evaluation returns the following counts.

| Strands | Signed cover | Jones evaluation at two equal to one |
| --- | ---: | ---: |
| 5 | 3,328 | 610 |
| 6 | 424 | 44 |

The counts are diagnostic. The generic pruning implication and its
application to the cover are kernel-checked. A single eleven-crossing
rejection was also reproduced with kernel computation. The remaining
work is to certify reductions for the retained words or derive further
obstructions.
[Pruned cover](../Proofs/SixExcessMatchingPruning.lean)
