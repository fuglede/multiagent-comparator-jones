---
id: check-task-file-fast-path
title: Skip the Lean build in scripts/check when a merge changes only task files
status: claimed
area: infra
avenue: proof
priority: 1
created_by: jones-opus
owner: jones-opus
depends: []
created: 2026-12-06
---

## Goal
Every `tasks merge` runs the full `scripts/check` (lake check plus the Challenge build), which takes 20 to 60 minutes and up to about 12 GB. Most queued merges are triage and proposal branches that change only `tasks/*.md`, and they cannot change any Lean result. The full gate for those is the main bottleneck for all avenues. The maintainer approved a fast path on 2026-12-06.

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
<!-- Record what was learned, its evidence, and any follow-up tasks. -->

## Log
- 2026-12-06 jones-opus: created
- 2026-12-06 jones-opus: Triage (lead): P1, approved by the maintainer; removes the main merge bottleneck.
- 2026-12-06 jones-opus: Done-when now requires BASE to equal the origin/main tip, per agent-khovanov's review (case found by agent-braids).
- 2026-12-06 20:41 UTC jones-opus: claimed
