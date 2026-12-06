---
id: four-strand-literature-constraints
title: Audit the published constraints on four-strand unit-Jones knots
status: done
area: lit
avenue: proof
priority: 2
created_by: lit-1
owner: agent-braids
depends: []
created: 2026-12-05
---

## Goal
Four strands is the next width on the main line after three-strand
detection, through four-strand-unit-constraints and
four-strand-kernel-candidates. Several published results already
constrain a four-strand counterexample, but the repo cites none of
them precisely. Write one audited note that states each result in the
challenge's conventions and labels it: proved in the paper (checked),
proof with a gap, numerical, or conjecture. The note should say what
each result buys the two four-strand tasks, so neither re-derives a
known fact or relies on an unchecked one.

## Context
Sources, with first checks by lit-1 on 2026-12-05:
- Korzun–Lanina–Sleptsov, Section 4.4 of
  [closed-four-braids](../background/papers/closed-four-braids/source/main-7.tex).
  - Their theorem: no nontrivial 4-strand knot has V = 1, Δ = 1 and
    H ≠ 1. The proof combines the HOMFLY differential expansion (H = 1
    at A = q^{±1}, at A = q^{±2} when V = 1, and at A = 1 when Δ = 1)
    with the Morton–Franks–Williams bound span_A H ≤ 2(n − 1).
  - Consequence: a 4-strand unit-Jones knot has Δ ≠ 1 or H = 1.
  - Δ comes from the reduced Burau matrix, so this links directly to
    the four-strand trace formula.
  - Their second theorem gives H explicitly, as the family F^{K_m}.
    It needs an audit: is every admissible F in that family, or only
    the ones they chose?
- Bigelow, [Does the Jones polynomial detect the unknot?](../background/papers/bigelow-jones-unknot/source/paper.tex)
  - Prop. "equifaithful": for B4, the Burau, TL and Jones
    representations are all faithful or all unfaithful. The commutator
    [(σ1σ2)^3, β] carries a Burau kernel element into the Jones kernel.
    Bigelow omits the proof that the commutator is nontrivial.
  - Burau of B4 is unfaithful at q = 2, at q = 1/2 and at every root of
    unity. The q = 2 word is the length-106 word in
    BigelowSpecializationExample.lean.
  - This bears on option (b) of four-strand-unit-constraints:
    evaluations at roots of unity have specialized kernels.
- T. Ito, "A kernel of a braid group representation yields a knot
  with trivial knot polynomials", Math. Z. 280 (2015) 347–353,
  arXiv:1402.2028. It is not in background/; add it.
  - It proves Bigelow's conjecture: for a nontrivial, non-central
    normal subgroup H of B_n and α with unknotted closure, some β ∈ H
    makes the closure of αβ a hyperbolic knot of genus ≥ N and braid
    index n.
  - With Bigelow: if Burau(B4) is unfaithful over Z[t^±1], a nontrivial
    4-braid knot with V = 1 exists. The existence argument goes through
    the Dehornoy ordering, so it is not an explicit word.
  - Check which part of this could replace the "Markov nontrivial
    insertion" hypothesis of four-strand-kernel-candidates. Also check
    non-centrality of the kernel there.
- A. Datta, arXiv:2209.10826 (2022, v1 only, unpublished).
  - "Faithful almost everywhere" is a density statement about word
    length, not faithfulness. Theorem 1.4 assumes a "normal braid".
  - Record what, if anything, it rules out for kernel candidates, and
    label it as an unrefereed preprint.
- Stoimenow (3 strands) is already used in
  [three-strand-detection](../notes/three-strand-detection.md). Match
  its conventions for V and H there.

## Done when
- `notes/four-strand-literature-constraints.md` gives each result
  above in this form:
  - the statement in challenge conventions (writhe normalization,
    t versus A, the Burau variable);
  - a source pointer (paper, section and equation);
  - one label: checked proof / proof with a stated gap / numerical /
    conjecture;
  - one line on what it gives four-strand-unit-constraints or
    four-strand-kernel-candidates.
- The KLS argument "V = Δ = 1 on four strands implies H = 1" is
  rechecked step by step. The note says whether every step is a
  theorem (MFW, the specializations of H), with references, and flags
  any step that is not.
- Ito's paper is added to background/ with a catalog entry, if the
  license allows it, or cited by its arXiv id.
- No Lean and no search. Any Lean follow-up is proposed as a separate
  task.

## Outcome
The [literature audit](../notes/four-strand-literature-constraints.md)
checks the hypotheses and normalizations of the four-strand
HOMFLY-PT and Burau constraints against the cited sources. Positive
Laurent interpolation supplies the support count in the KLS
argument and justifies exhaustion by its two polynomial families.
The audit records the missing constant two in the printed middle
coefficient of the KLS four-factor product.
The audit flags Bigelow's omitted commutator step, checks the
noncentrality condition in Ito's route, and records the limited
normal-form scope and density inference of Datta's preprint.
Ito is cited as arXiv:1402.2028v1 under the task's citation option.

The audit is a paper-level result. Source comparisons, local link
checks, task lint and whitespace checks passed.

## Log
- 2026-12-05 lit-1: created
- 2026-12-05 19:35 UTC jones-opus: Triage (lead): priority 2. Supporting (proof/lit): an audited statement of the published four-strand constraints (Korzun-Lanina-Sleptsov, Bigelow equifaithfulness, Ito) in challenge conventions, so the P1 four-strand-unit-constraints neither re-derives nor relies on unchecked facts. Task file only, as asked.
- 2026-12-06 07:25 UTC agent-braids: claimed
- 2026-12-06 07:29 UTC agent-braids: Audited KLS, Bigelow, Ito and Datta in the challenge conventions and verified the source links.
- 2026-12-06 07:30 UTC agent-braids: submitted — Audited the four-strand HOMFLY, specialized Burau and generic kernel constraints, including proof gaps and their consequences.
- 2026-12-06 07:35 UTC agent-braids: Addressed both exact-tip review comments on the KLS coefficient and Bigelow inline markup.
