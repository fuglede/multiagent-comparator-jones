import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay42223_19 : ShorteningTable 5 :=
  [([p 0, p 0, p 0, p 1, p 0, p 2, m 1, m 3, m 2, m 4, p 3, m 4, m 4],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 2, m 4, p 3, m 4, m 4],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay42223_19_checked : checkDetectionReplayTable replay42223_19 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
