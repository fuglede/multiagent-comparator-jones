import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths12 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, p 2, p 1, m 0, p 3, m 2, m 1, m 1, p 3, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, p 3, m 2, m 1, m 1, p 3, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 0, p 3, m 2, m 1, m 1, p 3, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1],
    .fixed 4 [.cycle 3, .braid 0 0 1], .exchange 1 8 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle
    7, .braid 0 0 2], .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 0, m 3, m 3, p 2, p 1, p 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 1 1 1], .exchange 1 7 true, .fixed 4
    [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1],
    .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 0, m 3, m 3, p 2, p 1, p 1, p 2, p 3], [.fixed 4 [.cycle 12, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 1 1 1], .flype 7 2 10 false, .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4
    [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 0, m 3, m 3, m 2, p 1, p 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 1 1 1], .flype 8 2 9 false, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0],
    .exchange 4 9 true, .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle
    5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, m 3, m 3, m 2, p 1, p 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 1 1 1], .flype 8 2 9 false, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4
    [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, m 3, m 3, m 2, p 1, p 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 0, m 3, m 3, m 2, p 1, p 1, p 2, p 3], [.fixed 4 [.cycle 12, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 1 1 1], .flype 7 2 10 false, .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4
    [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, m 0, m 3, m 3, p 2, m 1, m 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 1 1 1], .fixed 4 [.cycle 12, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 2 9 false, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4
    [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 3], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, m 3, m 3, p 2, m 1, m 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 1 1 1], .flype 8 2 9 false, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4
    [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, m 3, m 3, p 2, m 1, m 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, p 3, p 3, m 2, m 1, m 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, m 0, m 3, m 3, m 2, m 1, m 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 0, m 3, m 3, m 2, m 1, m 1, p 2, p 3], [.fixed 4 [.cycle 12, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 2], .fixed 4 [.cycle 1, .braid 0 0
    2], .trim 1 false])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths12_checked : checkReplayTableFor shorteningTarget paths12 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
