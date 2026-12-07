import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths63 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 2, p 1, m 3, p 2, m 1, m 3, m 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .flype 7 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4
    [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed
    4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 4, .braid 0 0 5], .fixed 4 [.cycle 12, .braid 1 1 1], .trim
    1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 3, m 3, m 2, p 1, m 2, p 1, m 2, p 3], [.fixed 4 [.cycle 12, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 1, .braid 0 0
    1], .trim 1 false]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 3, m 3, p 2, m 1, p 2, p 1, p 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .flype 11 2 6 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 5], .fixed 4
    [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, p 3, p 2, m 1, p 2, p 1, m 3, m 3, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 5], .fixed 4 [.cycle 12, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 3, p 3, m 2, p 1, m 2, p 1, m 2, m 3], [.flype 6 2 7 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 1, m 0, p 2, p 1, p 1, m 3, p 2, m 3, m 3, m 2, p 1, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .flype 5 2 12 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 12 3 4 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13,
    .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 1, m 3, m 3, p 2, p 2, p 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 1, p 3, p 3, m 2, m 2, p 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, m 3, m 2, m 2, p 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 1, m 3, m 3, m 2, m 2, p 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, m 3, p 2, p 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 1, m 3, m 3, p 2, p 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, p 3, m 2, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, p 1, p 1, m 3, m 3, m 2, m 2, p 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .flype 3 2 5 false, .fixed 4 [.cycle
    13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 1, m 3, m 3, p 2, p 2, m 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths63_checked : checkReplayTableFor shorteningTarget paths63 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
