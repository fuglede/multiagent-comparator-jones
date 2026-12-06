import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier5342

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths3 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, m 0, p 2, p 1, p 0, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, m 0, p 2, p 1, p 0, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 8, .braid 1 1 2],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, m 0, p 2, p 1, m 0, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, m 0, p 2, p 1, m 0, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 8, .braid 1 1 2],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, p 0, m 2, m 1, m 0, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, m 0, m 0, p 2, m 1, p 0, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, m 0, p 2, m 1, p 0, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 8, .braid 1 1 2],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, m 0, p 2, m 1, m 0, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, m 0, p 2, m 1, m 0, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 8, .braid 1 1 2],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, m 0, p 2, p 3, m 2, p 1, p 3, p 2, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, m 3, p 2, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, m 0, p 2, p 3, m 2, p 1, p 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, m 0, p 2, p 2, p 1, p 3, m 2, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, m 0, m 2, m 2, p 1, p 3, m 2, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 0, p 2, p 2, m 1, m 3, p 2, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths3_checked : checkReplayTableFor shorteningTarget paths3 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5342
