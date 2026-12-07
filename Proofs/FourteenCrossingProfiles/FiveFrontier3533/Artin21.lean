import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier3533

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths21 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, m 2, m 1, m 1, p 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 1, p 3, m 2, m 1, m 1, p 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 1, m 3, m 2, m 1, m 1, p 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 1, m 3, p 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 1, m 3, p 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 1, m 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 1, m 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 1, m 3, m 2, m 1, m 1, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 1, p 3, p 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, p 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 1, m 3, p 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 1, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 11, .exposeCycle
    3], .fixed 4 [.cycle 1, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 false]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, m 1, p 3, m 2, p 1, p 1, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths21_checked : checkReplayTableFor shorteningTarget paths21 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3533
