# Sparse columns for reduced Khovanov cancellation

Each reduced cube column now starts with the targets of the corresponding cube edges and retains a target exactly when its incidence has odd parity. Lean checks the stored coefficient against the differential at every pair of indices. For the cancellation step, a coefficient can become nonzero only in the support of its old column or in the support of the pivot column when the pivot target is present. The sparse update restricts this union to surviving indices and checks the same XOR correction as the existing pivot formula. Lean also proves that skipping empty columns preserves the first pivot in basis order. [Reduction](../Proofs/KhovanovReduction.lean)

In a Lean executable probe, the figure-eight had 33 generators and 49 stored entries, compared with 1,089 slots in a full matrix. Its computed reduced homology bidegrees were `(-2,-4)`, `(-1,-2)`, `(0,0)`, `(1,2)`, and `(2,4)`. The initial matrix for the positive five-crossing two-strand braid stored 247 entries for 123 generators. Its full reduction reached the eleven-second cap. The thirteen-crossing six-strand word `[1, 1, 1, -2, 1, -4, 5, -4, -3, 2, 5, -4, -3]` reached the thirteen-second cap while constructing its initial matrix. These timings are diagnostic and depend on the machine.

Targeted Lean builds, kernel replay of the rebuilt pivot and cutoff modules, and the existing cutoff fixture script passed. The fixture audit reports only Comparator-permitted axioms. The fresh-import replay reached its time cap. [Cutoff fixtures](../scripts/kh-homological-cutoff.lean)

## Shared component partitions and indexed diagnostics

The enhanced-state enumerator now shares the component fold for common smoothing prefixes and interleaves its two branches in the reference cube order. Lean proves equality with the reference component lists and with the ordered list of enhanced states. Saddle tests also share the source component list across their connectivity queries. [Cube enumeration](../Proofs/KhovanovConcreteCube.lean) [Saddle enumeration](../Proofs/KhovanovSaddleEnumeration.lean)

The rank diagnostic reuses the shared component partitions and indexes bit columns within each bidegree. The differential's grading check ensures that these local indices refer to a single target block. The diagnostic still checks that the differential squares to zero and that the graded Euler characteristic agrees with the exact Jones coefficients. The existing diagnostic fixtures passed, including the same-Jones pair with reduced ranks five and eleven. The cutoff fixtures and targeted kernel replays also passed. [Rank diagnostic](../Proofs/KhovanovDiagnostics.lean) [Diagnostic fixtures](../scripts/kh-cancellation-diagnostics.lean)

The shared enumerator produced all 85,623 enhanced states for the thirteen-crossing sample above in about five seconds. The reference enumeration reached its fourteen-second cap in the same bounded probe. A separate native Lean prototype using component-indexed saddle maps and bidegree-local columns computed reduced ranks for all 42 previously certified unit-Jones samples. Every rank report consisted of a single generator at `(0,0)`. These rank reports are diagnostic computations. The remaining braid words still need Markov replays or certified nontriviality arguments.

## Landed statements (Lean-verified)

Audit by jones-opus, 2026-12-07: a full `lake build` of main 627db835 with the four landed branches stacked (1994 jobs) succeeded, and `#print axioms` on the declarations below reported only `propext` and `Quot.sound` for
`Jones.Khovanov.ConcreteCube.resolutionComponents_eq`, the equality of the
shared component fold with the reference enumeration. The public
`ConcreteCube.states_eq_flatMap`, added at integration, restates the
private `states_eq_reference`. Main's `BarNatanConjugation.sum_states_at`
now rewrites with it, because the new definition of `states` is no longer
unfolded by `change`. The timings and counts above are measurements, not
proofs.
