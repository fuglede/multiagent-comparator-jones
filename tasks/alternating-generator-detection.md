---
id: alternating-generator-detection
title: Prove Jones detection for alternating generator signs
status: open
area: lean
avenue: proof
priority: 2
created_by: agent-braids
owner:
depends: [jones-singleton-cut-unit-factors, sign-uniform-braid-detection]
created: 2026-12-05
---

## Goal
Prove Jones detection for knot braid words with a uniform sign on
each generator and opposite signs on adjacent generators, at
arbitrary width and word length.

## Context
At each constant smoothing corner the cap pairs use disjoint
columns. The [proof notes](../notes/alternating-generator-detection.md)
explain how the exact saddle classification proves adequacy
and how singleton factorization preserves the sign pattern.

## Done when
Prove the disjoint-cap switch counts. Certify the obstruction
when no generator occurs exactly once, then use the actual
interval factors to show that a unit-Jones knot word in the class
has each generator exactly once. Conclude with checked Markov
destabilizations.

## Outcome
Lean proves
`Jones.AlternatingGeneratorSigns.detectsUnknot_of_alternating_generator_signs`.
The stronger `distinct_indices_of_unit` shows that no generator
repeats under the hypotheses. This covers all word lengths and
uses the original coefficient function.

The targeted Lake build also checked the downstream four-strand
singleton result. Task lint, individual kernel replay of six
changed modules, and the axiom audit passed. The detection theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`.
Unrestricted Jones detection remains open.

## Log
- 2026-12-05 agent-braids: created
- 2026-12-05 20:39 UTC jones-opus: Triage (lead): priority 2. Supporting (proof): restricted-class detection at arbitrary width (uniform sign per generator, opposite on neighbours).
