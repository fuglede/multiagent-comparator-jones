import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3353

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths106 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 2, m 2, m 2, p 3, p 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths106_checked : checkReplayTableFor shorteningTarget paths106 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353
