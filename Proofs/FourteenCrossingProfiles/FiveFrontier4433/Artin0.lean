import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths0 : ShorteningTable 4 := [
  ([p 0, p 1, m 0, p 1, m 0, m 2, m 1, p 0, m 3, p 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 6, .exposeCycle
    2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .fixed 4 [.cycle 12, .braid 0
    0 0], .fixed 4 [.cycle 11, .braid 1 1 1], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 0, m 3, m 3, p 2, m 1, m 3, p 2], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .flype 4 2 4 false, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 1 4], .fixed 4
    [.cycle 1, .braid 0 0 4], .fixed 4 [.cycle 11, .braid 0 0 4], .fixed 4 [.cycle 12, .braid 0 0 0],
    .exchange 7 13 true, .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4
    [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 0, m 3, p 2, m 1, m 3, m 3, p 2], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 1 4], .fixed 4 [.cycle 1, .braid 0 0 4],
    .fixed 4 [.cycle 11, .braid 0 0 4], .fixed 4 [.cycle 12, .braid 0 0 0], .exchange 7 13 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, m 0, m 3, m 3, m 2, p 1, m 2, p 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .flype 4 2 5 false, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 1 4], .fixed 4
    [.cycle 5, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, m 0, p 3, m 2, p 1, m 2, m 3, m 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 1 4], .fixed 4 [.cycle 5, .braid 2 2 2],
    .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, m 3, p 2, m 1, p 0, p 2, p 1, p 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 2, m 3, m 3, p 2, m 1, m 0, p 2, p 1, p 1, p 3], [.flype 5 2 8 false, .fixed 4
    [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, p 2, m 3, m 3, p 2, m 1, p 0, p 2, m 1, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, p 2, m 3, m 3, p 2, m 1, m 0, p 2, m 1, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 0, p 2, m 3, m 3, p 2, m 1, m 0, p 2, m 1, m 1, p 3], [.flype 5 2 8 false, .fixed 4
    [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, m 1, p 0, p 3, p 3, m 2, p 1, p 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, m 2, m 2, m 1, m 0, p 3, p 3, m 2, m 1, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 0, p 3, m 2, p 3, p 3, m 2, p 1, p 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 0, m 3, p 2, m 3, m 3, m 2, p 1, p 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, m 3, p 2, m 3, m 3, m 2, p 1, p 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
