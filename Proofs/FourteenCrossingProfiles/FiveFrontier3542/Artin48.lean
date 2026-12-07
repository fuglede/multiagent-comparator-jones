import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3542

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths48 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, p 2, p 3, m 2, m 1, p 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 2, p 1, m 0, p 1, m 2, p 3, m 2, m 1, p 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, m 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 2, m 1, p 0, m 1, m 2, m 3, p 2, m 1, m 3, m 2, p 1], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .flype 7 2 5 true, .fixed 4 [.cycle 3, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 6, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 4], .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 1 1 1], .fixed
    4 [.cycle 2, .braid 1 1 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 2, m 1, p 0, m 1, m 2, p 3, m 2, p 1, p 3, p 2, m 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, m 1, p 0, m 1, p 2, m 3, p 2, p 1, m 3, p 2, m 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 2, m 1, p 0, m 1, m 2, m 3, p 2, m 1, m 3, p 2, m 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .flype 3 2 4 true, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4
    [.cycle 2, .exposeCycle 1], .flype 0 3 11 true, .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2,
    .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 2, p 1, m 0, p 1, p 2, p 3, m 2, m 1, p 3, m 2, m 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, p 2, m 3, p 2, m 1, m 3, m 2, m 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, m 3, m 2, m 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, p 3, m 2, m 2, p 1, m 2, p 1, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 12, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 true]),
  ([p 0, p 0, m 1, m 1, p 0, m 1, m 2, p 3, m 2, p 3, p 2, m 1, p 2, p 1], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .flype 13 2 3 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 1, m 0, p 1, m 2, m 2, p 3, m 2, m 1, p 3, p 2, m 1], [.flype 0 2 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 1, m 0, p 1, m 2, m 2, m 3, p 2, p 1, m 3, p 2, m 1], [.flype 0 2 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 2, p 1, m 0, m 3, p 2, m 1, m 1, m 3, p 2, p 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0
    1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths48_checked : checkReplayTableFor shorteningTarget paths48 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
