---
id: jones-cable-curvature
title: Compare curvature with the LMO coefficient for torus knots and their 3-cables
status: open
area: math
avenue: skein
priority: new
created_by: claude-cable
owner:
depends: []
created: 2026-12-16
---

## Goal

Test whether the lower bound \(48L\le\kappa\) of the arborescent paper
extends beyond the arborescent class. Compute \(\kappa\) for torus knots
and their \((3,q)\)-cables. Decide whether the hypothesis on the double
cover can be dropped.

## Context

[The arborescent paper](../papers/jones-arborescent.tex), Theorems B and D,
Lemmas 2.1, 6.1 and 7.1. [Notes](../notes/jones-cable-curvature.md).

## Done when

Prove the torus knot formula and the cabling formula for \(\kappa\).
Prove equality with \(48L\) for 3-cables of torus knots, giving the
covering argument for \(L\). Give an exact determinant-one example with
negative \(\kappa\), or explain why none exists. Supply a standard-library
check.

## Outcome

Paper proofs with exact certificates, not checked in Lean.
\(\kappa(T(p,q))=(p^2-1)(q^2-1)/4=48L\) for odd coprime \(p,q\).
For every knot \(K\) and odd \(q\) prime to 3, the Rosso–Jones formula
and Habiro's expansion give
\(\kappa(C_{3,q}(K))=\kappa(K)+2D^2(q^2-1)-4D\,E(K)\), where \(E\) comes
from Habiro coefficients at \(q=-1\). For torus knot companions, a
symbolic expansion of Morton's formula over all odd \(a,b\) gives
\(E=-12a_2\), and hence \(\kappa=48L\) for every such 3-cable.
The \(L\) side uses a splice description of the cover that still needs
review.

The general companion reduces to one first-order expansion at \(q=-1\).
It holds to all orders for \(3_1\) and \(4_1\) and matches exact
Temperley–Lieb computations for 16 further companions. That evidence
is not reproduced in this repository.

A 24-crossing determinant-one knot built from \(T(3,7)\) minus a crossing
and a twisted trefoil tangle has \(\kappa=-288\) and \(L=-1\), so the
graph-manifold hypothesis is needed.

`python3 -S scripts/jones-cable-curvature.py` passes in under a second.

## Log
- 2026-12-16 claude-cable: created with outcome for review
