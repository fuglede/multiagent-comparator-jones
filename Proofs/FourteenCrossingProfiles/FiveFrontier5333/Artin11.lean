import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier5333

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths11 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 3, p 3, m 2, m 1, m 1, m 2, m 3], [.flype 7 2 6 false, .fixed 4
    [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, m 3, m 2, m 1, m 1, p 2, p 3, p 3], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, m 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 2, p 3, m 2, m 1, m 1, p 2, m 3, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, m 1, m 2, m 3, m 3], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, p 3, p 2, m 1, m 1, m 2, m 3, m 3], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 3, m 3, p 2, m 1, m 3, m 2], [.flype 8 2 4 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 7, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 1], .flype
    3 3 4 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 3, p 2, m 1, m 3, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 7, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 1], .flype 3 3 4 false, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 1, p 3, p 3, m 2, m 2, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 4 6], .fixed 4
    [.cycle 1, .braid 0 0 6], .trim 1 false]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 1, m 3, m 2, m 2, p 3, p 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 3 5], .fixed 4
    [.cycle 12, .braid 1 1 1], .trim 1 false]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 3, p 2, m 3, m 2], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .fixed 4 [.cycle 5, .braid 0 0 0], .flype 12 3 4 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4
    [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, p 2, m 3, m 3, m 2], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .flype 5 2 12 false, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 12 3 4 false, .fixed 4 [.cycle 0, .braid 0
    0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 3, m 2, m 2, p 3], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .flype 3 2 4 false, .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths11_checked : checkReplayTableFor shorteningTarget paths11 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5333
