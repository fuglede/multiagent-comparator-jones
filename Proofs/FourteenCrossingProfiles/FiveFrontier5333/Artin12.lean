import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier5333

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths12 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, m 2, m 3, m 3], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths12_checked : checkReplayTableFor shorteningTarget paths12 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5333
