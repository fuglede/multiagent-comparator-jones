import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths54 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, m 2, p 3, p 3, p 2, m 1, m 1, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 3, p 3, p 2, m 1, m 1, m 2, p 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .flype 10 2 7 false, .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 9, .braid 0 0 3], .fixed 4
    [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 3, p 2, m 1, m 1, p 2, m 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 3, p 3, p 2, m 1, m 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, m 3, m 2, p 1, p 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, m 3, m 3, m 2, p 1, p 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 3, m 2, m 1, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 3, p 3, m 2, m 1, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 2, m 3, m 3, m 2, m 1, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 2, m 3, m 3, m 2, m 1, m 1, m 2, p 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .flype 4 2 7 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4
    [.cycle 6, .braid 0 0 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, m 3, p 2, p 1, p 1, p 2, m 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, m 3, m 2, p 1, p 1, p 2, m 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 3, m 2, m 1, m 1, p 2, m 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 3, m 3, m 2, m 1, m 1, p 2, m 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .flype 4 2 7 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4
    [.cycle 6, .braid 0 0 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 2, m 3, m 3, p 2, p 1, p 1, m 2, m 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths54_checked : checkReplayTableFor shorteningTarget paths54 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
