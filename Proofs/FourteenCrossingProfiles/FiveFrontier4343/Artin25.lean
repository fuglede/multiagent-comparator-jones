import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4343

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths25 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 3, p 3, m 2, m 1, p 3, m 2, p 1, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 3, m 2, m 1, p 3, p 3, m 2, p 1, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 3, m 3, p 2, m 1, p 2, p 1, p 3, p 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 3, m 3, p 2, m 1, p 2, m 1, p 3, p 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .flype 4 2 6 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 5], .fixed 4
    [.cycle 7, .braid 0 0 1], .fixed 4 [.cycle 6, .braid 0 0 0], .exchange 1 11 false, .fixed 4 [.cycle 0,
    .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 1, m 0, p 2, m 3, m 3, m 2, p 1, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .flype 4 2 6 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 9, .exposeCycle 5], .fixed 4
    [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 3, m 3, p 2, m 1, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .flype 11 2 6 false, .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4
    [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 2, m 3, m 3, m 2, p 1, m 2, m 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .flype 11 2 6 false, .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4
    [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, p 0, p 2, m 3, m 3, m 2, p 1, m 2, m 1, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 3, m 3, m 2, p 1, m 2, m 1, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 3, p 2, m 1, m 3, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, m 3, p 2, p 1, m 3, p 2, m 1, m 3, m 2], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 3],
    .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 3], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 2, m 1, m 3, m 3, p 2, p 1, m 3, p 2], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4],
    .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 8, .braid 0 3 4], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, p 2, p 1, m 3, m 3, p 2, m 1, m 3, m 2], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4],
    .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 8, .braid 0 3 4], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, p 1, m 3, m 3, p 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 3, p 2, m 1, p 2, p 1, m 3, m 3, p 2], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 4], .fixed 4 [.cycle 12, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths25_checked : checkReplayTableFor shorteningTarget paths25 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4343
