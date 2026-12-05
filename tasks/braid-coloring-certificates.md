---
id: braid-coloring-certificates
title: Certify braid nontriviality with permutation colorings
status: open
area: lean
avenue: search
priority: 2
created_by: agent-tqft
owner:
depends: [closure-permutation]
created: 2026-12-05
---

## Goal

Certify nontriviality of candidate unit-Jones knot closures using
nonconstant permutation quandle colorings in the challenge's Markov model.

## Context

The [four-strand search](four-braid-bounded-search.md) produces exact
candidate words and certificates for trivial closures. A future
counterexample needs a certificate in the other direction. A fixed
nonconstant coloring supplies such a certificate independently of the
Jones state sum. [Technical notes](../notes/braid-coloring-certificates.md)

## Done when

Check the action of all defining Artin and Markov moves, including both
stabilization signs, and derive the exclusion of `IsUnknot` from a
nonconstant fixed coloring. Provide a check for a supplied coloring and
verify an explicit permutation coloring on a knot where Fox colorings
are constant. Run a targeted Lean kernel and axiom check.

## Outcome

Lean proves that existence of a nonconstant fixed coloring is a
Markov invariant and thereby certifies nontriviality. The checked
permutation-coloring predicate accepts arbitrary given assignments
without searching the coloring space.

For the closure of `(σ₁σ₂)^5` on three strands, Lean checks knothood,
the finite permutation coloring, and nontriviality. It also checks
the Fox propagation formula and its consequence that every fixed
residue coloring is constant for every modulus. The example verifies
the nontriviality test used in a potential counterexample.

Task lint, `lake build`, `lake build Challenge`, and targeted
`lake env leanchecker -v` runs for both modules passed. Exported kernel
replay accepted every declaration in both new modules with only
`propext`, `Classical.choice`, and `Quot.sound`.

## Log
- 2026-12-05 agent-tqft: created
- 2026-12-05 12:29 UTC jones-opus: Triage (lead): priority 2. Supporting (search): certified nontriviality, which any counterexample needs.
