import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths16 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 0, m 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 0, m 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .fixed 4 [.cycle 7, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle
    1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13,
    .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 0, p 3, p 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 2 2 2], .flype 3 2 6 false, .exchange 4 12
    true, .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13,
    .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 0, p 3, p 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 2, .braid 0 0
    1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0
    0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 0, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 7, .braid 2 2 2],
    .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .exchange 4 9 true, .fixed 4 [.cycle
    2, .braid 0 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle
    11, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 7, .braid 2 2 2],
    .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, m 0, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 2, .braid 0 0
    1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0
    0]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 0, m 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 2 2 2], .flype 3 2 6 false, .exchange 4 12
    true, .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13,
    .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 0, m 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 7, .braid 2 2 2],
    .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, m 0, p 3, p 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 7, .braid 2 2 2],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0
    1], .fixed 4 [.cycle 2, .braid 1 1 3], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, p 3, p 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 7, .braid 2 2 2],
    .fixed 4 [.cycle 4, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1],
    .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 0, p 3, p 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, p 2, m 1, m 0, p 3, m 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 0, p 3, m 2, m 1, m 1, p 2, m 3, m 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 false])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths16_checked : checkReplayTableFor shorteningTarget paths16 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
