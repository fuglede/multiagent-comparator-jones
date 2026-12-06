import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4442

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths32 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 1, p 0, p 2, m 3, p 2, m 3, m 2, p 1, m 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 3, p 2, m 3, m 2, p 1, m 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 2, p 3, m 2, m 1, p 3, m 2, p 1, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 2, m 3, p 2, m 1, m 3, m 2, p 1, p 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .braid 3 3 3], .fixed 4 [.cycle 3, .exposeCycle 4], .fixed
    4 [.cycle 3, .braid 0 0 0], .flype 9 2 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 3]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, m 2, p 3, m 2, p 1, p 3, p 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 2, m 3, p 2, p 1, m 3, p 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 2, m 3, p 2, m 1, m 3, p 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, p 2, p 3, m 2, p 1, p 3, m 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, p 2, p 3, m 2, m 1, p 3, m 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 2, p 2, m 3, p 2, m 1, m 3, m 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, m 2, m 3, p 2, m 1, m 3, m 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, m 2, m 2, m 1, p 3, m 2, m 1, m 1, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 3, p 2, m 1, m 3, m 2, m 2, p 1, p 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 4 4 4], .fixed 4 [.cycle 3, .exposeCycle 5], .flype
    12 2 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .flype 3 4 8 true, .fixed 4 [.cycle 8, .braid 0 0 4],
    .fixed 4 [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 3, m 2, p 1, p 3, p 2, p 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 3, m 2, m 1, p 3, p 2, p 2, m 1, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths32_checked : checkReplayTableFor shorteningTarget paths32 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442
