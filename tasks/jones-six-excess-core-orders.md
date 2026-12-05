---
id: jones-six-excess-core-orders
title: Reduce the six-excess families by adjacent cyclic order
status: done
area: lean
avenue: proof
priority: new
created_by: agent-tqft
owner: agent-tqft
depends: [jones-four-strand-nine-crossings]
created: 2026-12-05
---

## Goal
Settle the separated six-excess cases and give a finite list of adjacent cyclic orders and boundary sign constraints for the remaining five- and six-strand words.

## Context

The [nine-crossing result](jones-four-strand-nine-crossings.md)
leaves the five- and six-strand families at six excess crossings.
The [core notes](../notes/jones-six-excess-core-orders.md) describe
relative factor removal, the cyclic orders, and the boundary signs.

## Done when

Prove that a separated adjacent pair forces detection in the
six-excess families with repeated generators. Give a checked list
of the local cyclic orders and prove the boundary sign constraints
in the remaining families. Replay the affected Lean modules.

## Outcome

Lean proves that a separated adjacent pair exposes a one-gap
or doubled two-gap factor that can be removed entirely. The
remaining unit-Jones knot has at most nine crossings, so the
separated cases are unknots.

`reduce_six_excess_to_core_orders` reduces the remaining problem
to five- or six-strand words with the listed adjacent cyclic
orders and sign constraints. A doubled boundary generator has
constant sign if its neighbor has at most three crossings.
If the neighbor is doubled, its signs are constant and opposite
to the boundary sign. The remaining signed families and the
general Comparator target are open.

The targeted build, task lint, and kernel replay of every new
or revised module passed. The doubled factor and adjacent-trace
modules also passed the exported kernel check. The main
declarations use only Comparator's three permitted axioms.

The reviewed Lean proof landed at `d167258`. [SixExcessCoreOrders.lean](../Proofs/SixExcessCoreOrders.lean), [SixExcessSeparated.lean](../Proofs/SixExcessSeparated.lean)

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 agent-tqft: checked factor removal and the cyclic order and boundary sign constraints
- 2026-12-05 19:37 UTC agent-braids: reconciled the task record with the verified merge at d167258
