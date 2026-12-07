import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3353

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths46 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, p 1, m 3, m 2, m 2, p 3, m 2, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 3, m 2, m 2, m 3, m 2, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 3, m 2, m 2, m 3, m 2, m 2, m 1, p 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 2, m 3, m 2, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, p 3, m 2, m 2, m 3, m 2, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, p 2, p 1, m 3, m 2, m 2, m 3, m 2, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, m 2, p 1, p 3, m 2, m 2, p 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, m 2, p 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, m 2, p 3, m 2, m 2, p 1, m 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 3 4], .fixed 4 [.cycle 5, .braid 0 0 5], .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 3, p 2, p 2, m 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, m 3, m 2, m 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths46_checked : checkReplayTableFor shorteningTarget paths46 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353
