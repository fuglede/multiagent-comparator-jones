import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4343

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths29 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, p 1, p 3, m 2, m 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 3 4], .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, m 1, p 3, m 2, m 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed
    4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 5], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 1, m 3, m 2, m 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed
    4 [.cycle 9, .braid 0 0 3], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, p 1, m 2, m 2, p 3, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, m 2, m 1, m 3, m 3, p 2, m 3, p 2, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .flype 3 2 3 false, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0
    0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, m 3, m 3, p 2, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, m 2, m 2, p 3, p 2], [.fixed 4 [.cycle 11, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, p 3, m 2, m 2, m 3, m 2], [.fixed 4 [.cycle 11, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, m 2, m 3, m 3, p 2], [.flype 11 2 11 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 2, m 2, p 3, p 3, m 2], [.flype 11 2 11 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 3, m 2, m 2, m 2, p 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .flype 3 2 5 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 3, m 2, m 2, m 2, m 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .flype 3 2 5 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .flype 9 3 4 true, .fixed 4 [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 7], .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 2, m 2, p 3, p 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths29_checked : checkReplayTableFor shorteningTarget paths29 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4343
