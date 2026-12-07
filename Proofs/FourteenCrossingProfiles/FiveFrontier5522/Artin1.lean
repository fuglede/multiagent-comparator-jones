import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier5522

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths1 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, m 1, p 3, m 2, m 1, m 1, m 1, p 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, p 2, m 1, m 1, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths1_checked : checkReplayTableFor shorteningTarget paths1 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5522
