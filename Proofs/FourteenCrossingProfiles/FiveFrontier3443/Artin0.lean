import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths0 : ShorteningTable 4 := [
  ([p 0, p 1, m 0, p 1, m 2, m 2, m 1, m 0, p 3, m 2, p 1, p 3, m 2, p 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .exchange 1 7 true, .fixed 4 [.cycle 6, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 13, .exposeCycle 1],
    .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 1, m 0, p 1, m 2, m 1, m 0, p 3, m 2, m 2, p 1, p 3, m 2, p 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle
    1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 1, m 0, p 1, m 2, p 1, m 0, m 3, m 2, m 2, p 1, p 3, m 2, p 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .exchange 1 6 true, .fixed 4 [.cycle 5, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed
    4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, m 0, p 3, p 2, p 2, m 1, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 0 1 2], .fixed 4 [.cycle 3, .braid 0 0 2],
    .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, m 0, m 3, p 2, p 2, m 1, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, m 0, m 3, p 2, p 2, m 1, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 1, m 0, p 1, m 2, p 1, m 0, m 3, m 2, m 2, m 1, p 3, m 2, p 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .exchange 1 6 true, .fixed 4 [.cycle 5, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed
    4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 1, m 0, p 1, m 2, m 1, m 0, p 3, p 2, p 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 1, m 0, p 1, p 2, m 1, p 0, p 3, m 2, m 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 1, m 0, p 1, m 2, m 1, p 0, p 3, m 2, m 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 1, m 0, p 1, p 2, m 1, m 0, p 3, m 2, m 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 1, m 0, p 1, m 2, m 1, p 0, m 3, m 2, m 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 0, .braid 0 0 0],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 0 1 2],
    .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 0, m 3, p 2, p 2, m 1, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 4],
    .fixed 4 [.cycle 8, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0
    0 1], .trim 1 true]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, p 0, p 3, m 2, p 1, p 3, m 2, p 3, p 2], [.fixed 4 [.cycle 5, .exposeCycle
    2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 4], .fixed 4 [.cycle 4, .braid 0 0
    0], .fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0
    3]]),
  ([p 0, p 1, m 0, p 1, m 2, m 1, m 0, p 3, m 2, p 1, p 3, m 2, p 3, p 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 7, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
