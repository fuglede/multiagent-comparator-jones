import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier2552

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths6 : ShorteningTable 4 := [
  ([p 0, m 1, m 1, p 2, m 3, m 2, p 1, m 0, p 1, m 2, m 2, p 3, p 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, p 3, m 2, p 1, m 0, p 1, p 2, p 2, m 3, p 2, m 1], [.exchange 4 11 false, .fixed 4
    [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, p 3, p 2, p 1, m 0, p 1, m 2, m 2, m 3, p 2, m 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, m 3, p 2, p 1, m 0, p 1, m 2, m 2, m 3, p 2, m 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, p 3, m 2, p 1, m 0, p 1, m 2, m 2, m 3, p 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, m 3, m 2, p 1, m 0, p 1, m 2, m 2, m 3, p 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, p 3, p 2, p 1, m 0, p 1, p 2, p 2, p 3, m 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, m 3, p 2, p 1, m 0, p 1, p 2, p 2, p 3, m 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, p 3, m 2, p 1, m 0, p 1, p 2, p 2, p 3, m 2, m 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, m 3, m 2, p 1, m 0, p 1, p 2, p 2, p 3, m 2, m 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, m 3, p 2, p 1, m 0, p 1, m 2, m 2, p 3, m 2, m 1], [.exchange 4 11 false, .fixed 4
    [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, p 3, p 2, p 1, m 0, p 1, p 2, p 2, m 3, m 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, m 3, p 2, p 1, m 0, p 1, p 2, p 2, m 3, m 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, m 2, m 3, p 2, p 1, m 0, p 1, p 2, p 2, m 3, m 2, m 1], [.exchange 0 7 true, .fixed 4
    [.cycle 6, .braid 0 0 0], .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, m 1, m 1, p 2, p 3, m 2, p 1, m 0, p 1, p 2, p 2, m 3, m 2, m 1], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 4]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths6_checked : checkReplayTableFor shorteningTarget paths6 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
