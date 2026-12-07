import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier5333

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths7 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 1, m 0, m 0, p 1, p 2, p 3, p 2, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 6, .cancel 0 7]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, p 1, p 2, p 3, p 2, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 6, .cancel 0 7]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, m 1, p 2, m 1, m 3, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, m 1, p 2, m 1, m 3, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 7, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 2, .braid 1 1 3], .fixed 4 [.cycle 1, .braid 0 0 3], .trim 1 false]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, m 1, p 2, m 1, p 3, p 2, p 2, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, m 1, p 2, m 1, p 3, p 2, p 2, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 7, .exposeCycle 5], .fixed 4 [.cycle 3, .braid 2 2 2], .fixed 4 [.cycle 3, .braid 2 2 2],
    .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 false]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, m 3, m 3, p 2, m 1, m 3, p 2, p 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 3, m 3, p 2, m 1, m 3, m 2, p 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .flype 4 2 4 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 7, .exposeCycle 7], .fixed 4
    [.cycle 6, .braid 0 0 1], .flype 3 3 4 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13,
    .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 3, m 3, p 2, p 1, m 3, p 2, m 1], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, m 3, m 3, p 2, m 1, m 3, p 2, m 1], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, m 3, m 3, p 2, m 1, m 3, p 2, m 1], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 2, m 3, m 3, p 2, m 1, m 3, m 2, m 1], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, m 3, m 3, p 2, p 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, m 3, m 3, m 2, p 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 7, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 1],
    .flype 3 3 4 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 3, p 2, p 1, m 3, m 3, p 2, m 1], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths7_checked : checkReplayTableFor shorteningTarget paths7 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5333
