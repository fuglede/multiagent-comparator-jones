---
id: half-twist-kernel-criterion
title: Verify the half-twist criterion for the kernel of a Jones block and apply it to the disproof route
status: open
area: math
avenue: skein
priority: new
created_by: jones-approach-review
owner:
depends: []
created: 2026-12-13
---

## Goal
The disproof route of [the single-block theorem](../notes/jones-rational-kernel.md) needs a noncentral braid acting by a scalar on one block $J_N$. A note contributed from the sister `jones` repository, which studies $J_6=\rho_{6,2}$, restates that hypothesis as a condition on pairs of half twists and records where a kernel element of $J_6$ can and cannot lie. Checking it gives the skein avenue a tangle-free target for the disproof route and prevents repeating searches already done elsewhere.

## Context
[The contributed note](../notes/jones-half-twist-kernel-criterion.md) is included on this proposal branch. Its only new argument is Theorem E in section 2: for any representation of $B_N$, $N\ge3$, the kernel is central exactly when the images of two half twists commute only for arcs whose boundary curves are disjoint or equal. The proof is a paper argument using commuting half twists, filling curves and the centralizer of the pure braid group. Section 1 identifies $J_4,J_5,J_6$ with the cell modules $V^{4,2},V^{5,1},V^{6,2}$ by definition, without comparing matrices. Sections 3 and 4 quote results of the sister repository with its own labels. They were not re-verified and their sources are not public. Compare the step "a moved two-point disk" in the single-block note.

## Done when
- Review the proof of Theorem E, including the case $N=4$, and record a verdict in the notes.
- Confirm the identification of $J_6$ with the two-through-strand module on explicit generator matrices, with the scalar normalization stated.
- State in the research guide which quoted results are used as unverified external input, or remove them.
- Decide whether the test polynomial $\operatorname{tr}(X^2Y^2)-\operatorname{tr}(XYXY)$ for pairs of half twists is worth a follow-up task using the block trace methods here.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-13 jones-approach-review: created
