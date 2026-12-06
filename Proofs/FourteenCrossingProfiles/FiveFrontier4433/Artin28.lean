import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier4433

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths28 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, m 1, p 2, p 3, p 3, m 2, m 1, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 1, m 3, m 2, m 2, p 1, p 3, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 11, .braid 0 2 2], .fixed 4 [.cycle 4, .braid 0 3 5], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1
    false]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, m 1, m 3, p 2, p 2, m 1, p 3, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 1, p 1, m 3, m 2, m 2, m 1, p 3, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, m 2, m 2, m 1, p 3, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 1, m 0, p 2, m 1, m 1, p 3, p 2, p 2, m 1, m 3, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, p 2, p 2, m 1, m 3, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 1, m 1, p 2, p 3, m 2, m 1, p 3, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, m 2, m 1, m 3, m 3, p 2, m 3, p 2, p 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 2 4 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, p 2, m 3, m 2, p 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 2 4 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, p 2, m 3, p 2, m 1], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .flype 3 2 3 false, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0
    0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, m 3, m 3, p 2, p 1], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 3, m 3, m 2, p 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 13, .braid 0 0 0], .flype 2 4 12 true, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2,
    .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 3, m 3, p 2, m 1], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4
    [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, m 2, m 2, p 1, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 0, .exposeCycle 3], .flype 2 4 12 true, .fixed 4 [.cycle 12,
    .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths28_checked : checkReplayTableFor shorteningTarget paths28 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433
