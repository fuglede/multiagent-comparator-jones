import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3452

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths66 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 2, p 1, m 2, p 3, m 2, m 2, p 1], [.exchange 6 10 false, .fixed 4
    [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .flype 4 2 3 true, .fixed 4 [.cycle 12,
    .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 3 4], .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 10,
    .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, p 2, m 1, p 3, p 2, m 1, p 2, m 3, m 2, m 2, p 1], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, p 1, m 2, m 3, m 2, m 2, p 1], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .flype 4 2 3 true, .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle
    2, .braid 1 3 4], .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, p 1, m 2, m 3, m 2, m 2, p 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 1, p 2, p 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 1, p 2, p 3, p 2, p 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, p 1, m 2, p 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, p 3, m 2, p 1, m 2, p 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, p 1, m 2, p 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, p 1, m 2, p 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, p 1, m 2, p 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, p 2, m 1, p 2, m 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 2, m 1, p 2, m 3, p 2, p 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, p 3, m 2, p 1, m 2, m 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, p 1, m 2, m 3, p 2, p 2, m 1], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths66_checked : checkReplayTableFor shorteningTarget paths66 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
