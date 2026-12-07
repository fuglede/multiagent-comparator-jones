import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths45 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, p 3, p 3, m 2, m 2, m 3, m 2, p 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 3, m 2, m 2, p 3, p 2, m 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 3, m 2, m 2, m 3, p 2, m 1], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .flype 3 2 4 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, m 3, m 3, p 2, p 2, p 3, m 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, p 3, p 3, m 2, m 2, p 3, m 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, p 1, m 3, m 3, m 2, m 2, p 3, m 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, p 1, m 2, m 3, m 3, p 2, m 3, p 2, p 1], [.flype 8 2 3 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, m 1, m 3, m 2, m 2, p 3, p 3, p 2, p 1], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, p 1, p 3, m 2, m 2, m 3, m 3, p 2, p 1], [.flype 10 2 11 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 2, m 2, p 3, p 3, m 2, p 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 2 3 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 2, p 3, p 3, m 2, p 1], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, m 3, m 2, m 2, p 3, p 3, m 2, p 1], [.flype 10 2 11 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, p 2, m 3, m 3, m 2, p 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 2 3 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, m 2, m 3, m 3, m 2, p 1], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 2, p 3, p 3, p 2, m 1], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths45_checked : checkReplayTableFor shorteningTarget paths45 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
