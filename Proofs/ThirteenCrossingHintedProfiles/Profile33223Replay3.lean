import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33223_3 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, m 0, p 4, m 3, p 2, m 1, m 1, p 4, m 3, m 2, p 4],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle
      1, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33223_3_checked : checkDetectionReplayTable replay33223_3 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
