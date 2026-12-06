import Proofs.EKTClaspBraid
import Proofs.GaussReidemeisterEquivalence

/-! Checked planar Reidemeister reduction of the original 31-crossing EKT
representative. The search used shorter routes for overpasses and underpasses.
The certificate replays each route by local moves. -/

namespace Jones.EKT

open GaussReidemeister

private def reduction : List DiagramEdit := [
  .rotate 53,
  .move (.triangle 0 31 13),
  .move (.triangle 0 12 32),
  .move (.triangle 0 33 11),
  .move (.triangle 0 10 34),
  .move (.triangle 0 35 9),
  .move (.bigon 8 1),
  .rotate 44,
  .insertCurl 3 false true true,
  .move (.triangle 58 0 42),
  .move (.triangle 57 1 28),
  .move (.triangle 27 0 43),
  .move (.triangle 44 0 26),
  .move (.triangle 25 0 45),
  .move (.triangle 46 0 24),
  .move (.triangle 23 0 47),
  .insertCurl 4 false false false,
  .move (.triangle 5 3 13),
  .move (.triangle 50 1 58),
  .move (.triangle 51 2 6),
  .move (.triangle 12 3 52),
  .move (.triangle 53 3 11),
  .move (.triangle 10 3 54),
  .move (.triangle 55 3 9),
  .move (.triangle 7 2 56),
  .move (.bigon 32 30),
  .move (.bigon 11 31),
  .rotate 44,
  .move (.triangle 0 6 12),
  .move (.triangle 0 13 5),
  .move (.triangle 0 4 14),
  .move (.triangle 0 15 3),
  .move (.triangle 0 2 16),
  .move (.curl 0),
  .rotate 15,
  .insertCurl 4 false true false,
  .move (.triangle 52 0 38),
  .move (.triangle 39 0 51),
  .move (.triangle 50 0 40),
  .move (.triangle 41 0 49),
  .move (.triangle 48 0 42),
  .move (.bigon 29 30),
  .move (.triangle 41 0 17),
  .move (.triangle 42 1 29),
  .move (.triangle 16 0 30),
  .move (.triangle 31 0 15),
  .move (.triangle 14 0 32),
  .move (.triangle 33 0 13),
  .move (.triangle 12 0 34),
  .move (.triangle 11 1 43),
  .insertCurl 3 false true false,
  .move (.triangle 50 0 36),
  .move (.triangle 37 0 49),
  .move (.triangle 48 0 38),
  .move (.triangle 39 0 47),
  .move (.triangle 45 1 40),
  .move (.bigon 28 29),
  .rotate 39,
  .move (.triangle 1 37 25),
  .move (.triangle 1 24 38),
  .move (.triangle 1 39 23),
  .move (.triangle 1 22 40),
  .move (.triangle 1 41 21),
  .move (.triangle 0 42 8),
  .move (.triangle 0 7 43),
  .move (.triangle 0 44 6),
  .move (.triangle 0 5 45),
  .move (.triangle 0 46 4),
  .move (.triangle 1 3 20),
  .move (.curl 12),
  .move (.curl 10),
  .move (.bigon 6 22),
  .move (.bigon 21 5),
  .rotate 30,
  .insertCurl 2 false false false,
  .move (.triangle 3 1 13),
  .move (.triangle 12 1 4),
  .move (.triangle 5 1 11),
  .move (.triangle 10 1 6),
  .move (.triangle 26 0 9),
  .move (.triangle 8 0 25),
  .move (.bigon 28 27),
  .rotate 25,
  .move (.triangle 0 6 22),
  .move (.triangle 0 23 5),
  .move (.triangle 0 4 24),
  .move (.triangle 0 25 3),
  .move (.triangle 0 2 26),
  .move (.curl 4),
  .rotate 27,
  .move (.triangle 0 22 12),
  .move (.triangle 0 13 21),
  .move (.triangle 0 20 14),
  .move (.triangle 0 15 19),
  .insertCurl 2 true false true,
  .move (.triangle 1 3 18),
  .move (.triangle 0 20 4),
  .move (.bigon 14 2),
  .rotate 28,
  .insertCurl 2 false true true,
  .move (.triangle 30 0 8),
  .move (.triangle 9 0 29),
  .move (.triangle 28 0 10),
  .move (.triangle 11 0 27),
  .move (.triangle 26 0 12),
  .move (.bigon 7 28),
  .rotate 11,
  .move (.triangle 0 22 16),
  .move (.triangle 0 15 23),
  .move (.triangle 0 24 14),
  .move (.triangle 0 13 25),
  .move (.triangle 0 26 12),
  .move (.bigon 20 26),
  .move (.curl 3),
  .move (.bigon 15 27),
  .move (.bigon 25 19),
  .move (.bigon 18 24),
  .move (.bigon 23 17),
  .rotate 4,
  .move (.bigon 16 9),
  .move (.curl 13)
]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The original clasp Gauss diagram reduces to the crossingless circle. -/
theorem unitCandidateCode_diagramEquivalent_empty : DiagramEquivalent unitCandidateCode [] := by
  apply replayDiagram_sound (edits := reduction)
  decide +kernel

private theorem startAt_equivalent (g : Code) (e : Event) : DiagramEquivalent g (startAt e g) := by
  let pre := g.takeWhile (· != e)
  let suffix := g.dropWhile (· != e)
  have split : pre ++ suffix = g := List.takeWhile_append_dropWhile
  have dropEq : g.drop pre.length = suffix := by
    calc
      g.drop pre.length = (pre ++ suffix).drop pre.length := congrArg (List.drop pre.length) split.symm
      _ = suffix := List.drop_left
  have step := DiagramEquivalent.cycle pre suffix
  rw [split] at step
  change DiagramEquivalent g (g.drop pre.length ++ pre)
  rw [dropEq]
  exact step

/-- The Gauss diagram read from the certified braid also reduces to the
crossingless circle in the planar diagram model. -/
theorem unitCandidateBraid_diagramEquivalent_empty :
    ∃ (labels : List Nat) (g : Code), braidCode unitCandidateBraid labels = some g ∧
      DiagramEquivalent g [] := by
  obtain ⟨labels,g,h,reduce⟩ := unitCandidateBraid_realizes
  exact ⟨labels,g,h,(startAt_equivalent g _).trans
    (reduce.diagramEquivalent.trans unitCandidateCode_diagramEquivalent_empty)⟩

end Jones.EKT
