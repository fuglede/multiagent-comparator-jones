import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3452

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths110 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, p 2, m 1, p 2, m 3, p 2, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, m 1, m 1, p 3, p 2, m 1, p 2, m 3, p 2, p 2], [.exchange 7 11 false, .fixed 4
    [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, p 2, m 1, p 2, p 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 1, m 3, p 2, m 1, p 2, p 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 1, p 3, m 2, p 1, m 2, p 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 1, m 3, m 2, p 1, m 2, p 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .exchange 3 7 false, .fixed 4
    [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 1, p 3, p 2, m 1, p 2, m 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, p 1, p 1, m 3, p 2, m 1, p 2, m 3, m 2, m 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .flype 4 2 3 true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4
    [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 9 2 10 true, .fixed 4 [.cycle 10,
    .braid 0 0 2], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 1, p 3, m 2, p 1, m 2, m 3, m 2, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, p 2, m 1, p 2, p 2, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, p 1, m 2, p 3, p 2, p 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .flype 4 2 3 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 13 2 3
    true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid
    0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 2], .fixed 4 [.cycle 2, .cancel
    0 3]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 2, p 1, m 2, p 3, p 2, p 2], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, p 1, m 2, m 3, p 2, p 2], [.exchange 7 11 false, .fixed 4
    [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 2, p 1, m 2, m 3, p 2, p 2], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 0, .exposeCycle 4],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 1],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, p 1, m 2, m 1, m 3, p 2, m 3, m 2, m 2], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .flype 13 2 3 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4
    [.cycle 13, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths110_checked : checkReplayTableFor shorteningTarget paths110 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
