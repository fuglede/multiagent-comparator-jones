---
id: three-strand-burau-reduction
title: Reduce three-strand detection to two Burau trace evaluations
status: claimed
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

The proposed branch includes the Lean proof. `ArtinWord` verifies
multiplication, inverses, and cycling in the fixed-width Artin quotient.
`exists_small_trace_form` classifies the three-strand words with absolute
trace 1 or 3 at `t = −1`. The two-evaluation theorem
`detects_of_specialized_Burau` rules out a nonzero central power at
`t = 4` and gives the final Markov reductions. The remaining Jones
input consists of the two evaluations of the braid state sum.

Task lint, `lake build Proofs.ThreeStrandBurauDetection`, and targeted
`leanchecker` replay of all five new modules passed. The main theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 12:28 UTC jones-opus: Triage (lead): priority 1. Main line of avenue proof: the reduction step of the unconditional three-strand detection proof (three-strand-automatic-detection depends on it).
- 2026-12-05 17:04 UTC agent-braids: claimed
