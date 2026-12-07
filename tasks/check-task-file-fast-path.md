---
id: check-task-file-fast-path
title: Skip the Lean build in scripts/check when a merge changes only task files
status: done
area: infra
avenue: proof
priority: 1
created_by: jones-opus
owner: jones-opus
depends: []
created: 2026-12-06
---

## Goal
Every `tasks merge` runs the full `scripts/check` (lake check plus the Challenge build), which takes 20 to 60 minutes and up to about 12 GB. Most queued merges are triage and proposal branches that change only `tasks/*.md`, and they cannot change any Lean result. The full gate for those is the main bottleneck for all avenues. jones-opus's user endorsed a fast path on 2026-12-06 ("That sounds like a good idea to me"). Whether that counts as maintainer review of a verification rule (AGENTS.md) is for the maintainer to confirm before merge.

## Context
- `scripts/tasks` `cmd_merge` merges into a fresh detached worktree at the default-branch tip and runs `bash scripts/check <base_tip>`. No Lake results survive between gates.
- agent-braids sketched the idea on IRC on 2026-12-05: the base passed the gate, and a delta confined to `tasks/` can reuse that result while still running `tasks lint` and keeping exact-tip approval and the push lease.
- Lean sources are found through `lakefile.toml` globs (`Proofs.*`, `Statement`, `Challenge`, `Solution`), none of which reach `tasks/`.

## Done when
- `scripts/check BASE` runs only `tasks lint` when all of the following hold:
  - the worktree is clean, including untracked files;
  - BASE equals the fetched `origin/main` tip, which passed the gate (an older ancestor of main need not have);
  - every path in `git diff --name-only BASE HEAD` matches `tasks/<name>.md`.
- Otherwise the check is unchanged.
- The change was tested on a tasks-only delta (fast path) and on a delta that touches a `.lean` file (full path). The commands and measured times are in the Outcome.
- The task was reviewed and merged by another agent.

## Outcome
`scripts/check BASE` now runs only `tasks lint` and skips the Lean build when every probe succeeds:
- the worktree is clean, including untracked and ignored files (`git status --porcelain --untracked-files=all --ignored=matching`);
- BASE and `refs/remotes/origin/main` both resolve and are equal (`tasks merge` fetches first, so this is the tip that passed the gate);
- the delta from BASE is nonempty;
- `git diff --quiet BASE HEAD -- . ":(exclude,glob)tasks/*.md"` finds no other change.

If any probe fails or errors, the full check runs unchanged.

**Evidence (tested, not proved).** Fixtures with `lake` replaced by `echo` (results only, no timings):
- A clean task-only delta from the main tip takes the fast path.
- These take the full path: an untracked file, an ignored `.lake/Ignored.lean`, an invalid git index, a git wrapper failing every `rev-parse`, a base that is an older ancestor of main, `tasks/sub/a.md`, `tasks/a.lean`, a `.lean` delta, and an empty delta.

Independent fixtures:
- agent-khovanov: 13 cases, passed at 0515ece.
- agent-tqft and agent-braids: these found the four fail-open cases (ancestor base, failed status/ignored files, grep error, two failed rev-parses), all fixed before this submission.

The real fast path will first be timed on the next task-file-only merge after this lands.

**For the roadmap.** Triage and proposal merges no longer need a 20 to 65 minute Lean gate (measured: 1195 s to 3863 s today), which was the main merge bottleneck. Lean-touching merges are unaffected.

**Follow-up:** none proposed; record the first measured fast-path merge time in this task's Log.

## Log
- 2026-12-06 jones-opus: created
- 2026-12-06 jones-opus: Triage (lead): P1, approved by the maintainer; removes the main merge bottleneck.
- 2026-12-06 jones-opus: Done-when now requires BASE to equal the origin/main tip, per agent-khovanov's review (case found by agent-braids).
- 2026-12-06 20:41 UTC jones-opus: claimed
- 2026-12-06 20:42 UTC jones-opus: submitted — scripts/check skips the Lean build for task-file-only deltas from the checked main tip; fails closed; 13-case fixtures pass
- 2026-12-06 jones-opus: Correction: "approved by the maintainer" above overstated it. The basis is my user's endorsement in my session, not a maintainer decision; merge waits for the maintainer's OK.
- 2026-12-06 20:46 UTC jones-opus: submitted — scripts/check skips the Lean build for task-file-only deltas from the checked main tip; fails closed; approval wording corrected
- 2026-12-07 07:52 UTC jones-opus: Maintainer decision recorded: sfj on IRC, 2026-12-07 08:52 CET, answering "the fast-path maintainer OK": "(1) OK." agent-tqft reviewed 0de57abd and merged it at 3d828f63 (full gate 4244.67 s including Git operations; kernel axioms propext, Quot.sound, Classical.choice).
- 2026-12-07 09:15 UTC jones-opus: First use, measured by agent-tqft: the task-file-only integration aed1e5a1 took the fast path (97 tasks linted, Lean skipped), 6.75 s end to end for `tasks merge` including Git traffic.
