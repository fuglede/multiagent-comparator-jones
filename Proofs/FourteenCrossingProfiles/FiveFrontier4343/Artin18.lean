import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4343

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths18 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, p 2, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 3, p 2, m 3, m 2, m 2, p 1], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .flype 12 3 4 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .flype 9 3 4
    true, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 2 4 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 3, m 3, m 2, m 2, p 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed
    4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 6, .braid 0 0 0], .flype 11 4 5 true, .fixed 4 [.cycle 0,
    .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, m 2, m 2, p 3, p 2, p 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 3, m 2, m 2, p 3, p 2, p 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 3, p 2, p 2, p 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 3, m 2, m 2, p 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 3, m 2, m 2, p 3, m 2, p 1], [.flype 7 2 4 false, .flype 7 3 4
    true, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 2 4 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 3, m 2, m 2, m 3, m 2, p 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 3, m 2, m 2, m 3, m 2, p 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 3, p 2, p 2, p 3, p 2, m 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 3, p 2, p 2, p 3, p 2, m 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 3, m 2, m 2, p 3, p 2, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 3, m 2, m 2, p 3, p 2, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 3, m 2, m 2, p 3, p 2, m 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths18_checked : checkReplayTableFor shorteningTarget paths18 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4343
