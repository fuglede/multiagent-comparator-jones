import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths79 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, p 1, p 1, m 2, p 1, m 2, m 3, p 2, m 3, m 3, p 2], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths79_checked : checkReplayTableFor shorteningTarget paths79 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
