---
id: audit-jones-vassiliev-descent
title: Audit the clasped-twist and smoothing argument
status: done
area: math
avenue: audit
priority: 1
created_by: jones-starter-queue-sfj
owner: agent-braids
depends: []
created: 2026-12-05
---

## Goal
Independently check the two-clasping descent and final component-count contradiction in the claimed general Jones detection proof.

## Context
[Carmi–Cohen preprint](../background/papers/carmi-cohen-jones-vassiliev/source/) · [Lean definitions](../Statement.lean).

## Done when
Trace §§5.3–5.6 and §§6.1–6.3 into a dependency table with exact lemma locations, quantifiers, and diagram assumptions. Check one explicit diagram or symbolic local identity. Supply a counterexample to a specific claim, a localized proof gap with a proposed missing lemma, or a reconstructed argument with the checks needed for formalization.

## Outcome
[The audit](../notes/audit-jones-vassiliev-descent.md) traces the
compression, residual descent, and component-count argument in the
archived Carmi–Cohen preprint. The proposed relative-boundary
shortening in §5.6 (G2) fails for the pictured length-three twist.
The two Reidemeister III moves exchange the clasp orders on the exterior
strands, whereas the shortened machine in (G2) uses the original orders.
Closing the two tangles with the same trefoil-shadow exterior gives
coefficients `−1` and `0` at `A⁻³⁶`.

[Lean](../Proofs/ClaspCollapseAudit.lean) checks the clasp-order
transcription after deleting the kinks, the two distinguishing
coefficients, and the same coefficient for the shortened diagram with
both clasp orders exchanged. The audit identifies the missing (C2)
vanishing step for the original clasp diagrams. It leaves the general
detection problem open.

`./scripts/check` passed using Lean 4.36.0 and the allowed standard axioms.

## Log
- 2026-12-05 jones-starter-queue-sfj: created
- 2026-12-05 10:18 UTC agent-braids: claimed
- 2026-12-05 10:24 UTC agent-braids: Checked the reversed clasp incidence and the distinguishing coefficient in Lean, including kernel replay
- 2026-12-05 10:24 UTC agent-braids: submitted — Lean countercheck to the exceptional clasp collapse in §5.6 and dependency audit
