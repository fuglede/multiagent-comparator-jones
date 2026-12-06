import Proofs.FourteenCrossingProfiles.Seven422222Replay0
import Proofs.FourteenCrossingProfiles.Seven422222Replay1
import Proofs.FourteenCrossingProfiles.Seven422222Replay2
import Proofs.FourteenCrossingProfiles.Seven422222Replay3
import Proofs.FourteenCrossingProfiles.Seven422222Replay4

namespace Jones.FourteenCrossing.Seven422222Signings

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

private def localReplays : ShorteningTable 6 := [
  ([p 0,p 0,p 0,m 1,m 0,p 5,m 4,m 3,m 2,m 1,p 5,m 4,p 3,p 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,p 5,m 4,m 3,m 2,p 1,p 5,m 4,m 3,p 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,p 5,m 4,p 3,m 2,m 1,p 5,m 4,m 3,p 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,m 5,p 4,m 3,m 2,p 1,m 5,p 4,p 3,m 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,p 5,m 4,m 3,p 2,m 1,p 5,m 4,p 3,m 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,m 5,p 4,p 3,m 2,p 1,m 5,p 4,m 3,m 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,p 5,m 4,m 3,p 2,p 1,p 5,m 4,m 3,m 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,m 1,m 0,p 5,m 4,p 3,p 2,m 1,p 5,m 4,m 3,m 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]]),
  ([p 0,p 0,p 0,p 1,p 0,p 5,m 4,m 3,m 2,m 1,p 5,m 4,m 3,m 2],
   [.fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0
   0]])
]

private theorem localReplaysChecked : checkReplayTableFor shorteningTarget localReplays = true := by decide +kernel

private def conjugationCases : List (BraidWord 6) :=
  [Seven422222Replay0.input,Seven422222Replay1.input,Seven422222Replay2.input,
   Seven422222Replay3.input,Seven422222Replay4.input]

private theorem conjugationCasesDetect (w : BraidWord 6) (listed : w ∈ conjugationCases)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  simp only [conjugationCases,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact Seven422222Replay0.detects knot unit
  · exact Seven422222Replay1.detects knot unit
  · exact Seven422222Replay2.detects knot unit
  · exact Seven422222Replay3.detects knot unit
  · exact Seven422222Replay4.detects knot unit

/-- Fourteen signings of one order in the 4, 2, 2, 2, 2, 2 profile. -/
def signings : List (BraidWord 6) := localReplays.map Prod.fst ++ conjugationCases

theorem detects (w : BraidWord 6) (listed : w ∈ signings)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  rcases List.mem_append.mp listed with replay | conjugate
  · exact listedReplay_sound shorteningTarget detects_at_shorteningTarget localReplays localReplaysChecked
      w (decide_eq_true replay) knot unit
  · exact conjugationCasesDetect w conjugate knot unit

end Jones.FourteenCrossing.Seven422222Signings
