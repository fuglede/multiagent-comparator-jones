import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4442

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths25 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, p 3, m 2, p 1, m 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 0, m 3, m 2, p 1, m 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, p 2, p 1, m 0, m 3, m 2, p 1, m 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, m 3, m 2, p 1, m 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, m 0, p 2, m 1, p 3, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 0, p 2, p 1, m 3, p 2, m 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, m 0, p 2, p 1, p 3, m 2, m 1, p 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .exchange 1 6 true, .fixed 4 [.cycle 6, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4
    [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 0, p 2, p 1, m 3, p 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    1], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 0, p 2, p 1, m 3, p 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 5, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0
    0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0
    2]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 0, p 2, m 1, m 3, p 2, m 1, m 3, m 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 1],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, m 0, m 2, m 3, p 2, m 1, p 2, p 1, p 3, p 2], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 5]]),
  ([p 0, p 0, p 1, m 0, p 1, m 0, m 2, m 3, m 2, p 1, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 5]]),
  ([p 0, p 0, p 1, m 0, p 1, m 0, m 2, p 3, p 2, m 1, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 5, .braid 1 1 1],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 5]]),
  ([p 0, p 0, p 1, m 0, p 1, m 0, m 2, p 3, m 2, p 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 3 12 false, .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 1 1 1], .fixed 4
    [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 1, m 0, p 1, m 0, p 2, m 3, p 2, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 3 12 false, .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 1 1 1], .fixed 4
    [.cycle 8, .cancel 0 5]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths25_checked : checkReplayTableFor shorteningTarget paths25 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442
