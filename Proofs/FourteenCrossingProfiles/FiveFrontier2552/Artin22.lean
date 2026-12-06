import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier2552

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths22 : ShorteningTable 4 := [
  ([p 0, p 1, p 1, m 2, p 1, m 0, p 1, p 2, m 3, m 2, p 1, m 2, p 3, m 2], [.exchange 8 12 false, .fixed 4
    [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, m 2, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 1, m 2, p 1, m 0, p 1, m 2, p 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .exchange 7 12 true, .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4
    [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 5], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 1, m 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, p 2, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .exchange 7 12 true, .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4
    [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 5], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, p 2, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 1, p 1, m 2, p 1, m 0, p 1, p 2, p 3, m 2, p 1, m 2, m 3, m 2], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, m 2, p 3, p 2, m 1, p 2, p 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 3],
    .trim 1 true]),
  ([p 0, m 1, m 1, m 2, p 1, m 0, p 1, p 2, m 3, p 2, m 1, p 2, p 2, p 3], [.exchange 0 5 true, .fixed 4
    [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .fixed
    4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 1 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, p 2, p 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 1 1 3],
    .trim 1 true]),
  ([p 0, m 1, m 1, m 2, p 1, m 0, p 1, p 2, p 3, p 2, m 1, p 2, p 2, m 3], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .exchange 7 12 true, .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4
    [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, m 2, p 3, p 2, m 1, p 2, p 2, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    2], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, p 2, m 3, p 2, m 1, p 2, p 2, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    2], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 1, m 0, p 1, m 2, m 3, p 2, m 1, p 2, p 2, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    2], .trim 1 true]),
  ([p 0, m 1, m 1, m 1, p 0, m 1, p 2, p 2, m 3, p 2, m 1, p 2, p 3, m 2], [.exchange 8 12 false, .fixed 4
    [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths22_checked : checkReplayTableFor shorteningTarget paths22 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
