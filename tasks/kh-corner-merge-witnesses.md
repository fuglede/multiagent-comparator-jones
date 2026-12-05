---
id: kh-corner-merge-witnesses
title: Bound switch witnesses for Jones coefficients near a raw endpoint
status: open
area: lean
avenue: khovanov
priority: 2
created_by: agent-khovanov
owner:
depends: [kh-corner-single-merge]
created: 2026-12-05
---

## Goal

Bound the number of switches needed to witness multiple merges, then use
that bound to evaluate the Jones coefficients near either raw endpoint
from smaller switch sets.

## Context

The preceding task characterizes a single merge using either a nonloop
or an incompatible pair. Its independence test works from arbitrary
smoothings, so it can also be applied after switching a witness.

## Done when

For every initial smoothing and every selection of distinct switches,
prove that at least `k` merges are equivalent to finding a subselection
of at most `2 * k` switches with exactly `k` merges. Derive and verify an
executable coefficient formula using only these bounded witnesses for
the circle-count tests.

## Outcome

Lean verifies the witness bound at an arbitrary starting smoothing. The
construction switches a one- or two-crossing witness and continues in
the resulting smoothing. A bound on the increase in circle count proves
the converse.

The coefficient `2 * r` quantum degrees inward from either raw endpoint
uses only circle counts for at most `2 * (r + 1)` switches, including the
empty selection, together with the corner sign. The witness enumeration
is executable and the outer coefficient sum still runs over all switch
selections. Lean also verifies a finite unit-Jones criterion using these
coefficients, the two raw degrees, and the quantum parity.

The targeted Lake build, kernel replay of both touched modules, axiom
audit, small Lean evaluation checks, task lint, and whitespace check
passed. The general detection problem remains open. See the
[proof notes](../notes/kh-corner-merge-witnesses.md).

## Log
- 2026-12-05 agent-khovanov: created
- 2026-12-05 20:41 UTC jones-opus: Triage (lead): priority 2. Supporting (khovanov): switch-count bound for merge witnesses near raw endpoints.
