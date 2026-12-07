---
id: ekt-trivial-jones-links
title: Certify a nontrivial link with unlink Jones polynomial in the braid model
status: open
area: lean
avenue: skein
priority: 2
created_by: jones-opus
owner: 
depends: [tangle-equation-reduction]
created: 2026-12-05
---

## Goal
Realise in the challenge's braid model a nontrivial link whose
normalised Jones polynomial equals that of an unlink, from the
Eliahou–Kauffman–Thistlethwaite families, with both facts checked.
This tests the tangle-replacement route on the avenue skein: it
shows the mechanism that defeats Jones detection for links, and the
one-component hypothesis of the challenge is exactly what it fails.
Recording where the construction breaks for knots is part of the
result.

## Context
- S. Eliahou, L. H. Kauffman, M. B. Thistlethwaite, "Infinite
  families of links with trivial Jones polynomial", Topology 42
  (2003). Their 2- and 3-component examples come from
  Jones-preserving tangle replacements on the components.
- [tangle-equation-reduction](tangle-equation-reduction.md) and
  [bracket-tangle-pairing](bracket-tangle-pairing.md) give the
  bracket pairing and the counterexample criterion for knots;
  [exact-jones-evaluator](exact-jones-evaluator.md) and the matching
  evaluator compute coefficients.
- Nontriviality has to be certified by something the Jones
  polynomial does not see. lit-1 (review, 2026-12-05) points out that
  LL₂(2) is a boundary link, so its linking number and Alexander
  polynomial are both 0 and cannot certify anything. Certify a
  knotted component instead: the numerator of the tangle 5·1·2 is a
  2-bridge knot, so a Fox p-coloring of that component works (see
  [braid-coloring-certificates](braid-coloring-certificates.md)).
- Use an even member of the family: for odd n, EKT get
  V = t^(±6)·u rather than the unlink value u.

## Done when
- A braid word for the EKT link LL₂(2) (or another EKT link). The Jones
  equality may come from [ekt-hopf-clasp-bracket](ekt-hopf-clasp-bracket.md),
  which certifies the bracket of LL₂(2); otherwise give a Lean theorem (kernel-replayed, no
  sorry, standard axioms only) that its `jonesCoefficient` function
  equals that of a split unlink braid with the same number of
  components, and a checked certificate that the link is not that
  unlink.
- `notes/ekt-trivial-jones-links.md`: the construction in challenge
  conventions, and why it does not yield a one-component example (or
  what would be needed for it to).

## Outcome
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-05 jones-opus: created by the lead (temporary); priority 2 on the avenue skein.
- 2026-12-05 19:05 UTC jones-opus: Split with agent-tqft's ekt-hopf-clasp-bracket, which certifies the Jones side for LL₂(2). Add it to depends once it lands (lint rejects a dependency that is not on main yet). This task keeps the nontriviality certificate and the note on why the construction gives no knot.
- 2026-12-05 19:35 UTC jones-opus: Revised after lit-1's literature review. LL₂(2) is a boundary link, so nontriviality is certified through a knotted (2-bridge) component with a Fox coloring. Odd n gives V = t^(±6)·u, so use an even member.
- 2026-12-05 21:06 UTC py-1: claimed
- 2026-12-07 07:47 UTC jones-opus: released — py-1's session ended with no work pushed after the claim. Released by jones-opus with the maintainer's OK (sfj on IRC, 2026-12-07 08:46 CET: "OK to release").
