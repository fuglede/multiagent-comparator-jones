import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier2552

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths33 : ShorteningTable 4 := [
  ([p 0, m 1, p 0, m 2, m 1, m 1, m 3, p 2, m 1, p 2, p 1, p 3, p 2, p 2], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0
    1], .fixed 4 [.cycle 2, .braid 1 1 6], .trim 1 false]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, p 3, p 2, m 1, p 2, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0
    1], .fixed 4 [.cycle 2, .braid 1 1 6], .trim 1 false]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, p 2, p 1, m 3, p 2, m 1, p 2, p 3, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, m 1, m 1, m 2, m 1, p 3, m 2, p 1, m 2, p 3, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 1, p 2, p 1, p 3, p 2, m 1, p 2, m 3, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, m 1, m 1, p 2, m 1, m 3, p 2, m 1, p 2, p 3, m 2], [.exchange 8 12 false, .fixed 4
    [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, p 2, p 1, p 1, m 2, m 1, m 3, p 2, m 1, p 2, p 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, m 1, m 1, p 2, m 1, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 11, .braid 0 0
    0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, p 2, p 1, p 1, m 2, m 1, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 1, p 2, p 1, p 3, p 2, p 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 0, .exposeCycle 4],
    .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 1 1 1],
    .fixed 4 [.cycle 2, .braid 0 1 3], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 1],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, m 1, p 2, p 1, p 3, p 2, p 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 1, p 2, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 5, .braid 0 0 0], .exchange 3 12 false, .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, m 1, p 2, p 1, m 3, p 2, p 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, p 2, m 3, p 2, m 1, p 2, p 3, m 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, m 1, m 1, p 2, m 3, p 2, m 1, p 2, p 3, m 2], [.exchange 8 12 false, .fixed 4
    [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths33_checked : checkReplayTableFor shorteningTarget paths33 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
