import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths71 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 2, p 1, p 1, m 2, p 3, p 3, p 2], [.fixed 4 [.cycle 10, .exposeCycle
    4], .flype 1 2 8 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4
    [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, p 1, p 1, m 2, p 3, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, p 2, m 1, m 1, m 2, p 3, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, m 1, m 1, m 2, p 3, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 3, p 2, m 1, m 1, m 2, p 3, p 3, p 2], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed
    4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, m 1, m 1, m 2, p 3, p 3, p 2], [.flype 11 2 9 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed
    4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .flype 12 3 4 true, .fixed 4 [.cycle 0,
    .braid 0 0 0], .fixed 4 [.cycle 13, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 3 4], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 1, m 1, m 2, p 3, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 1, p 1, p 2, m 3, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, p 1, p 1, p 2, m 3, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, p 1, p 1, p 2, m 3, m 3, p 2], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed
    4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, p 1, p 1, p 2, m 3, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, m 1, m 1, p 2, m 3, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, p 2, p 1, p 1, m 2, m 3, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 1, p 1, m 2, m 3, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, p 1, p 1, m 2, m 3, m 3, p 2], [.fixed 4 [.cycle 10, .exposeCycle
    4], .flype 1 2 8 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4
    [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths71_checked : checkReplayTableFor shorteningTarget paths71 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
