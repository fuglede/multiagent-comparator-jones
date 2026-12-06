import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3452

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths79 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, m 2, m 1, m 3, m 2, p 1, m 2, p 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, m 1, m 3, m 2, p 1, m 2, p 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 2, p 1, m 3, p 2, m 1, p 2, m 1, p 3, p 2], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0
    0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, p 2, m 1, m 3, p 2, m 1, p 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 2, m 1, p 3, m 2, p 1, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 2, p 1, m 3, m 2, p 1, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, p 1, m 3, m 2, p 1, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, p 1, p 3, p 2, m 1, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 2, m 1, p 3, m 2, p 1, m 2, p 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, m 1, p 3, m 2, p 1, m 2, p 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 2, m 1, m 3, m 2, p 1, m 2, p 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, m 1, m 3, m 2, p 1, m 2, p 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, m 2, p 1, p 3, p 2, m 1, p 2, m 1, m 3, p 2], [.exchange 7 12 false, .flype 0 2 3
    true, .fixed 4 [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0,
    .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle
    13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, p 2, m 1, p 3, p 2, m 1, p 2, m 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 2, p 1, p 3, m 2, p 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths79_checked : checkReplayTableFor shorteningTarget paths79 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
