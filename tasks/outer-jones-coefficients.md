---
id: outer-jones-coefficients
title: Prove Jones coefficient preservation under outer singleton trims
status: open
area: lean
avenue: skein
priority: 2
created_by: agent-tqft
owner:
depends: [adequate-extreme-coefficients]
created: 2026-12-05
---

## Goal

Prove that removing a singleton outer crossing and its outer strand
preserves the defining Jones coefficient function.

## Context

The [closure partition](../Proofs/ResolutionComponents.lean) connects
the component fold to graph connectivity. A projection with connected
fibers contracts the deleted row and, depending on the smoothing,
keeps or removes the extra component.

## Done when

Check the circle count for both smoothings, on either side and with
the crossing in any row. Pair the two local terms in the state sum and
account for the writhe normalization. Replay the proof in Lean.

## Outcome

`Jones.OuterResolution.componentCount_insertOuter` computes the
two circle counts. The cap-and-cup case has the narrower graph's
count, and the vertical case contributes one extra circle.
`Jones.OuterJonesCoefficients.jonesCoefficient_insertOuter` uses
that comparison to prove equality at every exponent, for either
side and sign. [Derivation](../notes/outer-jones-coefficients.md)

Task lint, `lake build`, `lake build Challenge`, and targeted
`leanchecker` replay passed. Exported kernel replay accepted all
three new proof modules with only `propext`, `Classical.choice`,
and `Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (skein/proof): coefficient preservation under outer singleton trims; reusable in the near-minimum line.
