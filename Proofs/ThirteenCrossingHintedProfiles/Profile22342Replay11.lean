import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_11 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, m 1, m 3, p 4, p 3, m 2, p 3, p 2, p 4, p 3],
    [.fixed 5 [.cycle 4, .braid 1 1 1, .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2,
      .cancel 0 4]]),
   ([p 0, m 1, p 0, p 2, m 1, p 3, p 4, m 3, p 2, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 4, .braid 1 1 1, .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2,
      .cancel 0 4]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_11_checked : checkDetectionReplayTable replay22342_11 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
