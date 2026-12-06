import Proofs.FourteenCrossingProfileBatches

namespace Jones.FourteenCrossing.FiveFrontier2552

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def paths8 : ShorteningTable 4 := [
  ([p 0, p 1, p 1, m 2, m 2, p 1, m 0, m 3, m 2, p 1, m 2, m 1, p 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, p 1, m 0, p 3, p 2, m 1, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, p 1, p 1, m 2, m 2, p 1, m 0, p 3, p 2, m 1, p 2, p 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, p 1, m 0, p 3, m 2, p 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, p 1, p 1, m 2, m 2, p 1, m 0, p 3, m 2, p 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, m 1, m 0, m 3, m 2, p 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, p 1, p 1, m 2, m 2, m 1, m 0, m 3, m 2, p 1, m 2, m 1, m 3, p 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, p 1, m 0, p 3, p 2, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, p 1, p 1, m 2, m 2, p 1, m 0, p 3, p 2, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, m 1, p 0, m 3, p 2, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 5, .exposeCycle
    2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 13,
    .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, m 1, m 0, m 3, p 2, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, p 1, p 1, m 2, m 2, m 1, m 0, m 3, p 2, m 1, p 2, p 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, m 1, m 0, m 3, m 2, p 1, m 2, m 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, p 1, p 1, m 2, m 2, m 1, m 0, m 3, m 2, p 1, m 2, m 1, p 3, m 2], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .exchange 5 11 true, .fixed 4 [.cycle 10, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4
    [.cycle 0, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true]),
  ([p 0, m 1, m 1, p 2, p 2, m 1, p 0, p 3, p 2, m 1, p 2, p 1, m 3, m 2], [.fixed 4 [.cycle 5, .exposeCycle
    2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 13,
    .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 3], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paths8_checked : checkReplayTableFor shorteningTarget paths8 = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552
