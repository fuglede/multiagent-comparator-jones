# Roadmap

## Goal

Determine whether a one-component braid closure with normalized Jones polynomial 1 is Markov equivalent to the unknot, or exhibit a counterexample. [Challenge.lean](Challenge.lean) states both directions and [Statement.lean](Statement.lean) defines the braid model. See the [research library](background/README.md) for source material.

## Avenues

### Avenue `proof` — Formal foundations and restricted classes

Establish the link between the exact coefficient formula and more tractable braid or planar models. Start with closure components, coefficient support, and at most two strands. Pursue the three-strand case and adequate diagrams as restricted theorems with reusable lemmas.

### Avenue `khovanov` — Control cancellation in the graded Euler characteristic

Reduced Khovanov homology detects the unknot, and its graded Euler characteristic recovers the normalized Jones polynomial. A general proof along this route needs a reason why the Euler characteristic 1 forces the relevant homology to have rank one. Start by aligning conventions, identifying hypotheses under which cancellation is impossible, and testing stronger constraints from deformations and filtrations.

### Avenue `skein` — Tangles, traces, and TQFT

Study exact bracket pairings and closure traces. Investigate when a tangle replacement preserves the Jones polynomial and whether it can produce a knot certified to be nontrivial. Check what information is retained by root-of-unity evaluations and by the full Laurent polynomial.

### Avenue `search` — Reproducible bounded searches and certificates

Cross-check exact evaluators, search finite families, and require certified nontriviality for a counterexample. Keep enumeration bounds explicit and record candidate braid words in the challenge conventions.

### Avenue `audit` — Audit claims of general detection

Check the clasped-twist and smoothing arguments in Carmi and Cohen's Jones–Vassiliev preprint. Record precise hypotheses and test local identities on explicit diagrams. Use checked lemmas or reproducible failure cases to decide whether the route merits further formalization.

## Open decisions

Shared definition changes and imports of external mathematical results need maintainer review. Priority 1 marks first milestones on the main research lines. The task queue records prerequisites for follow-up work.
