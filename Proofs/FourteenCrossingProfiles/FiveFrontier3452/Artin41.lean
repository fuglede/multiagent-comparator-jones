import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3452

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths41 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 2, m 1, p 0, m 1, p 2, m 3, m 2, p 1, m 2, p 3, m 2], [.exchange 8 12 false, .fixed 4
    [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, p 2, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, m 2, p 1, m 0, p 1, p 2, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, m 1, p 0, m 1, p 2, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, m 2, m 2, m 1, p 3, m 2, p 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 1, m 0, m 2, p 1, m 2, m 3, p 2, m 1, m 3, m 2, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .flype 7 2 4 true, .fixed 4 [.cycle 3, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4
    [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 12, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 5], .fixed
    4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 1, p 0, m 1, p 2, p 2, m 3, p 2, m 1, p 2, p 3, m 2], [.exchange 8 12 false, .fixed 4
    [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 1, p 0, m 1, p 2, p 2, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 1, m 0, p 1, m 2, m 2, m 2, m 1, m 3, p 2, m 3, m 2], [.fixed 4 [.cycle 11, .braid 0 0
    0], .flype 13 2 3 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 1, m 0, m 2, m 1, p 3, m 2, p 1, m 2, p 3, p 2, p 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .flype 4 2 4 true, .fixed 4 [.cycle 3, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4
    [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 2], .fixed 4
    [.cycle 2, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 1, m 0, m 2, m 1, m 3, m 2, p 1, m 2, p 3, p 2, p 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 1, m 0, m 2, m 1, p 3, m 2, p 1, m 2, m 3, p 2, p 2], [.exchange 7 11 false, .fixed 4
    [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 1, m 0, m 2, m 1, m 3, m 2, p 1, m 2, m 3, p 2, p 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 1, .braid 0 0 0], .flype 3 2 4 true, .fixed 4 [.cycle 3, .exposeCycle 2], .fixed 4
    [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed
    4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 1, p 0, p 2, p 1, p 3, p 2, m 1, p 2, p 3, m 2, m 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 1, .braid 0 0 0], .flype 3 2 4 true, .fixed 4 [.cycle 3, .exposeCycle 2], .fixed 4
    [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed
    4 [.cycle 10, .cancel 0 3]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths41_checked : checkReplayTableFor shorteningTarget paths41 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
