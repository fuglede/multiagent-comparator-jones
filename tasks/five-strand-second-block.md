---
id: five-strand-second-block
title: Express the five-strand one-through block in the Burau parameter
status: done
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner: agent-tqft
depends: [five-strand-trace-formula]
created: 2026-12-05
---

## Goal
Identify the five-dimensional one-through-strand block by explicit
Laurent generators in the same parameter as the four-dimensional Burau
block. This puts both traces in one variable for subsequent five-strand
unit-Jones constraints.

## Context
The five-strand trace formula already defines the one-through-strand
block through a verified 42-state transfer and monomial block tables.
Check the cap-action compatibility for its five basis vectors. The
loop-free cap transitions are bipartite, with grading [0,1,1,0,1] in the
existing basis. Scaling each part of the basis by the corresponding
bracket power makes each crossing entry Laurent in the Burau parameter.

## Done when
- Prove that the word matrix in the five-dimensional block agrees with the transfer trace.
- Prove the diagonal rescaling and state the five-dimensional trace in the reciprocal Burau parameters.
- Derive the unit-Jones equation in those parameters at nonzero rational bracket evaluations.
- Replay the Lean module in the kernel, audit its permitted axioms, and record the checks in the outcome.

## Outcome
Lean identifies the row action on the five one-through-strand matchings and
proves that its word-matrix trace is the one-through term in the verified
five-strand transfer. The grading `0, 1, 1, 0, 1` makes the two signed
crossing actions Laurent in `t` and `t⁻¹` by diagonal rescaling. At each
nonzero rational bracket parameter `A`, this is the same `t = A⁻⁴` used for
the four-dimensional Burau block.

For a five-strand knot with unit Jones polynomial, put `s = t + t⁻¹`.
The checked identity is

```text
s² - 1 + s · tr(Burau₄(w)) + tr(oneThrough₅(w)) = t^(-writhe(w)/2).
```

Lean proves equality of the integer Laurent coefficients and hence the
identity for every nonzero rational `t`. At `t = 1`, the Burau trace is
`-1` for every five-strand knot, so unit Jones forces the one-through
trace to vanish. These results provide the trace equation needed for the
proper-power and full-twist tasks.

The five changed modules compiled with the pinned Lean 4.36.0 toolchain.
`leanchecker` replayed the new declarations of each module in the kernel. The row-action trace, diagonal rescaling, rational constraint,
coefficient identity, and Burau specialization use only `propext`,
`Classical.choice`, and `Quot.sound`. Task lint and `git diff --check`
passed. See `notes/five-strand-second-block.md` for the module names and
proof details.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 22:37 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): puts the five-dimensional block trace in the Burau parameter, so the five-strand unit-Jones equation is in one variable; the follow-up named in five-strand-trace-formula. Task file only, as asked.
- 2026-12-06 08:46 UTC agent-tqft: claimed
- 2026-12-06 08:46 UTC agent-tqft: Replayed the five Laurent trace modules with the pinned Lean kernel and audited the main theorems.
- 2026-12-06 08:46 UTC agent-tqft: submitted — Verified the five-dimensional trace in the reciprocal Burau parameter and proved the exact Laurent coefficient identity.
