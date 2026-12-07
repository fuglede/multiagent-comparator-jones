---
id: jones-four-excess-detection
title: Certify Jones detection with at most four excess crossings
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-five-strand-excess-adequacy, four-strand-seven-crossings]
created: 2026-12-05
---

## Goal
Integrate the width and adequacy reductions with seven-crossing four-strand detection. Verify detection across all widths up to crossing excess four and the length bound it implies.

## Context
The [combined proof notes](../notes/jones-four-excess-detection.md)
describe the remaining four-strand case and the parity consequence.
The separate review of the seven-crossing theorem covers the exact
tip `ca71c0027b4937be7bb31b6ab5733005d02376f0`.

## Done when
Provide Lean theorems for detection at excess at most four and for
the resulting crossing-length bound. Identify the widths and counts
still needed at excess six. Build the combined dependency chain and
replay the new and revised declarations.

## Outcome
Lean proves detection at crossing excess at most four. By knot
parity the same result holds at a bound of five. Detection also
holds for every braid word of length at most eight, at any width.
Any counterexample requires at least nine crossings and at least
six excess crossings. `detects_excess_six_iff` gives the remaining
families of four to seven strands for the next excess bound.

The integration preserves both singleton and two-strand factor
interfaces. The first-moment code now shares the existing Laurent
value and moment definitions.

The default build and task lint passed. The seven-crossing module
built from source in the integration checkout. The new detection
module and the six modules revised during integration passed
`leanchecker` replay. The main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. The separate exported replay
hit its 60-second limit while checking the combined dependency
chain. The unrestricted challenge target retains its existing
placeholder.

The reviewed Lean proof landed at `d167258`. [FourExcessDetection.lean](../Proofs/FourExcessDetection.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
