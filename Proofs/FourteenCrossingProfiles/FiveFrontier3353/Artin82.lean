import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3353

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths82 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, p 2, p 2, p 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, p 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, p 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, m 2, p 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 10, .exposeCycle
    4], .fixed 4 [.cycle 3, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0
    0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 10, .exposeCycle
    4], .fixed 4 [.cycle 3, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 1], .exchange 1 8 false, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed
    4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 10, .exposeCycle
    4], .fixed 4 [.cycle 3, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0
    0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 1], .fixed 4 [.cycle 1, .braid 0 0
    1], .fixed 4 [.cycle 3, .braid 0 0 3], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, m 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 3, m 2, m 2, m 1, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 3, p 2, p 2, p 1, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, p 1, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, p 1, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, p 3, m 2, m 2, p 1, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .cancel 0 1]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths82_checked : checkReplayTableFor shorteningTarget paths82 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353
