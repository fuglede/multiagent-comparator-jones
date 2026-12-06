import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3443

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths46 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, m 2, m 3, m 3, p 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, p 3, m 2, m 2, p 3, p 3, m 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, p 3, p 2, p 2, m 3, m 3, m 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, p 1, p 3, m 2, m 2, m 3, m 3, m 2, m 1], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, p 1, m 2, m 3, p 2, m 3, m 3, p 2, p 1], [.fixed 4 [.cycle 7, .braid 0 0 0],
    .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, m 2, m 2, m 2, p 1, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 3 12 true, .fixed 4 [.cycle 12,
    .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, p 3, m 2, m 2, m 2, m 1, m 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 3, m 2, p 3, m 2, m 2, m 1, m 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 2, m 3, m 3, p 2, p 2, p 1, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 3 12 true, .fixed 4 [.cycle 12,
    .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 2, p 3, p 3, m 2, m 2, p 1, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 3 12 true, .fixed 4 [.cycle 12,
    .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 2, m 2, p 3, m 2, m 1, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 2, m 2, m 2, m 1, p 3, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, m 2, m 2, p 1, m 3, m 3], [.flype 12 2 9 false, .flype 1 2 3
    true, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 3 12 true, .fixed
    4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 2, p 3, m 2, m 2, p 1, p 3, p 3], [.flype 12 2 10 false, .flype 1 2 3
    true, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 3 12 true, .fixed
    4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 2, p 3, p 2, p 2, p 1, m 3, m 3], [.flype 12 2 10 false, .flype 1 2 3
    true, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 3 12 true, .fixed
    4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths46_checked : checkReplayTableFor shorteningTarget paths46 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443
