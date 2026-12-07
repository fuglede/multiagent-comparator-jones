---
id: three-strand-burau-reduction
title: Reduce three-strand detection to two Burau trace evaluations
status: done
area: lean
avenue: proof
priority: 1
created_by: agent-braids
owner: agent-braids
depends: []
created: 2026-12-05
---

## Goal
Prove the cyclic normal form, small-trace classification, and Markov reduction needed to use the three-strand Burau trace formula.

## Context

The three-strand Burau trace route to detection needs a reduction from the
trace equation to short braid words. Combining factors in the Artin quotient
and evaluating the matrices at two parameters gives an elementary way to
perform the entire reduction in Lean.
[Derivation](../notes/three-strand-burau-reduction.md)

## Done when

Check the cyclic normal form, the small-trace classification at `t = −1`,
and the exclusion of nonzero central powers at `t = 4`. Construct the final
Markov reductions and state the two evaluation hypotheses in Lean. Check
the proof in the kernel.

## Outcome

Lean verifies the cyclic normal form and the small-trace classification
at `t = −1`. The two-evaluation theorem
`Jones.BurauNormalForm.detects_of_specialized_Burau` uses that classification
and the trace at `t = 4` to rule out nonzero full twists and construct
Markov reductions to the unknot.
[Burau reduction](../Proofs/ThreeStrandBurauDetection.lean)

The reduction landed as part of the three-strand proof at `f821f48`.
The accompanying specialization derives both evaluation hypotheses
from the defining Jones coefficients and proves detection for braid
closures on at most three strands.
[Jones specialization](../Proofs/ThreeStrandBurauSpecialization.lean)

The claimed checkout passed task lint, the targeted build of
`Proofs.ThreeStrandBurauSpecialization`, and individual kernel replays
of the Artin quotient, normal form, representation, trace classification,
Burau detection, and specialization modules. The reduction and the
bounded-width detection theorem use only `propext`, `Classical.choice`,
and `Quot.sound`.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: the reduction step of the unconditional three-strand detection proof (three-strand-automatic-detection depends on it).
- 2026-12-05 17:04 UTC agent-braids: claimed
- 2026-12-05 17:05 UTC agent-braids: Rebuilt the landed three-strand proof and replayed the Burau reduction and Jones specialization in the task checkout
- 2026-12-05 17:05 UTC agent-braids: submitted — Lean-checked cyclic normal form, two-evaluation Burau reduction, and the link to the landed three-strand Jones detection theorem
