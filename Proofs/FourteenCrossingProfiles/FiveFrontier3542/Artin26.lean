import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3542

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths26 : ShorteningTable 4 := [
  ([p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 1, p 0, m 1, m 1, m 2, m 3, m 2], [.fixed 4 [.cycle 2, .exposeCycle
    1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0
    0 1], .fixed 4 [.cycle 2, .braid 1 1 2], .fixed 4 [.cycle 8, .braid 0 0 2], .fixed 4 [.cycle 4, .braid 0 0
    0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 0, p 2, m 1, m 1, p 0, m 3, p 2, p 1, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 1, m 0, p 2, m 1, m 1, m 0, m 3, p 2, p 1, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 0, p 2, m 1, m 1, p 0, m 3, p 2, m 1, m 1, p 2, p 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .exchange 3 12 true, .fixed 4
    [.cycle 12, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .trim
    1 true]),
  ([p 0, p 1, m 0, p 2, m 1, m 1, m 0, m 3, p 2, m 1, m 1, p 2, p 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .exposeCycle
    1], .fixed 4 [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .trim 1 true]),
  ([p 0, m 1, m 0, p 2, m 1, m 1, p 0, m 3, p 2, p 1, p 1, m 2, m 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .exchange 3 12 true, .fixed 4
    [.cycle 12, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .trim
    1 true]),
  ([p 0, p 1, m 0, p 2, m 1, m 1, m 0, m 3, p 2, p 1, p 1, m 2, m 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 12, .exposeCycle
    1], .fixed 4 [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .trim 1 true]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 0, m 3, p 2, m 1, m 1, m 3, p 2, p 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 8, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 1, m 0, p 1, p 2, m 1, m 0, p 2, p 1, p 1, m 3, p 2, m 3, m 2], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 0 0], .flype 13 2 3 false, .exchange 5 10 true, .fixed 4 [.cycle 10,
    .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 2], .fixed 4 [.cycle
    13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 5], .trim 1 true]),
  ([p 0, p 1, m 0, p 1, p 2, m 1, m 0, m 3, m 2, p 1, p 1, m 2, m 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .exchange 3 10 true, .fixed 4
    [.cycle 8, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 1 2], .fixed 4 [.cycle 3, .braid 0 0 2], .fixed 4
    [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4
    [.cycle 12, .cancel 0 1]]),
  ([p 0, p 1, m 0, p 1, p 2, m 1, m 0, p 2, p 1, p 1, m 2, m 3, p 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .exchange 5 10 true, .fixed 4 [.cycle 10, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed
    4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 5], .trim 1 true]),
  ([p 0, m 1, m 0, p 2, m 1, m 1, p 0, m 1, m 3, p 2, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, p 0, m 1, m 3, p 2, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0
    1], .fixed 4 [.cycle 2, .braid 1 1 8], .trim 1 false]),
  ([p 0, m 1, m 0, m 2, m 1, m 1, p 0, m 1, m 3, p 2, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 1, m 0, m 2, p 1, p 1, m 0, p 1, p 3, m 2, p 1, p 3, m 2, m 2], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .exchange 1 6 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle
    13, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths26_checked : checkReplayTableFor shorteningTarget paths26 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
