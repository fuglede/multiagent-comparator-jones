---
id: three-strand-burau-trace
title: Formalize the three-strand Burau trace formula for the Jones coefficient
status: dropped
area: lean
avenue: proof
priority: new
created_by: jones-opus
owner:
depends: []
created: 2026-12-05
---

## Goal
Prove in Lean Jones' formula V = (-sqrt t)^e (t + 1/t + tr Burau) for every 3-strand word in the challenge's state-sum conventions. With Murasugi's classification it gives three-strand detection without Stoimenow's degree theorem or the Xu-Bennequin surface input.

## Context
- **Paper proof.** [notes/three-strand-burau-trace.md](../notes/three-strand-burau-trace.md) proves three-strand detection on paper from two inputs: this formula (J), and Murasugi's conjugacy classification of B₃ (Murasugi 1974; Baldwin arXiv:0804.3624, Thm 2.2). The case analysis is elementary: it counts terms in the trace equation and uses a positivity bound at t = −1.
- **Evidence for (J).** [scripts/three-strand-check.py](../scripts/three-strand-check.py) checks (J) exactly against a reimplementation of the Statement.lean state sum: all 87,381 words of length ≤ 8, 0 mismatches.
- **Comparison.** This is an alternative to the Stoimenow/Xu reduction in task three-strand-detection (`Proofs/ThreeStrandDetection.lean`). It replaces both of that reduction's geometric inputs with one representation-theoretic formula, plus Murasugi.
- **Model to follow.** The recursion in `Proofs/TwoStrandDetection.lean` (`jonesCoefficient_cons`). Jones 1987 §8.1 (`background/papers/jones-hecke/paper.txt` lines 1134–1170).

## Done when
A theorem in a new `Proofs/` module states, for every `w : BraidWord 2`, that `jonesCoefficient ⟨2, w⟩` equals the coefficient form of (−√t)^e(t + t⁻¹ + tr Bur(w)) under t = A⁻⁴. Bur is given by explicit 2×2 Laurent matrices. No `sorry`; `lake build` and `lake check` pass; the axioms are listed. The Burau traces of the three survivor words and of h = (σ₁σ₂)³ are stated as corollaries.

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-opus: created; the paper proof and the check script are included on this proposal branch
- 2026-12-05 12:30 UTC jones-opus: Triage (lead): dropped. Superseded by three-strand-automatic-detection, whose Done-when proves the trace formula directly from jonesCoefficient. Dropping my own proposal. notes/three-strand-burau-trace.md and its script stay on the branch as an independent numerical cross-check.
