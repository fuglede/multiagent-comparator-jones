import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier5423.Routes

namespace Jones.FourteenCrossing.FiveFrontier5423

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, m 0, p 1, p 0, m 2, p 1, m 0, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .flype 4 2 4 false, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4
    [.cycle 2, .braid 1 1 3], .fixed 4 [.cycle 1, .braid 0 0 3], .fixed 4 [.cycle 2, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 1, p 0, m 2, p 1, m 0, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 1 3],
    .fixed 4 [.cycle 1, .braid 0 0 3], .fixed 4 [.cycle 2, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 0, p 1, p 1, p 0, p 2, p 1, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 6, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 4], .fixed 4 [.cycle 0, .exposeCycle
    3], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 13,
    .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 2], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle
    11, .braid 0 0 1], .fixed 4 [.cycle 3, .braid 0 0 2], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 1, m 0, m 2, p 1, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 0, p 1, p 1, p 0, p 2, p 1, m 3, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 6, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 4], .fixed 4 [.cycle 0, .exposeCycle
    3], .fixed 4 [.cycle 2, .braid 0 0 2], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0
    0 3], .fixed 4 [.cycle 2, .braid 0 0 2], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 3, .braid 0
    0 3], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 1, m 0, m 2, p 1, m 3, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, m 0, p 1, p 1, p 3, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 6, .exposeCycle 5], .fixed 4 [.cycle 0, .exposeCycle
    5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12,
    .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 0, m 0, p 1, p 1, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0
    0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 0, m 0, p 1, p 1, p 3, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .fixed 4 [.cycle 7, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0
    0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0
    0 2], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, p 2, m 1, m 0, m 0, p 1, p 1, m 3, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 0
    0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, m 0, p 2, p 1, p 3, p 3, m 2, p 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, m 0, p 2, m 1, p 3, p 3, m 2, p 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, p 0, p 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, p 0, p 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 3, .braid 1 1 1], .fixed 4 [.cycle 2, .braid 1 2 3],
    .fixed 4 [.cycle 1, .braid 0 0 3], .trim 1 false]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, m 0, p 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

private def paths1 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, m 0, m 1, m 0, p 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 2 4 true, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4
    [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 0, p 1, m 0, m 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 2 4 true, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4
    [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, m 0, p 2, p 1, p 3, m 2, p 1, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, m 0, p 2, m 1, p 3, m 2, p 1, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, p 0, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, p 0, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .fixed 4 [.cycle 3, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 1 2],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, m 0, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, m 0, m 0, m 1, m 0, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 2 4 true, .fixed 4 [.cycle 11, .braid 0 2 2], .fixed 4
    [.cycle 1, .braid 0 0 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, p 1, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, p 0, p 0, p 1, m 0, m 2, p 1, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths1_checked : checkReplayTableFor shorteningTarget paths1 = true := by
  decide +kernel

private def paths2 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, m 1, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 2 4 true, .fixed 4 [.cycle 11, .braid 0 2 2], .fixed 4
    [.cycle 1, .braid 0 0 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, p 0, m 1, p 2, m 1, p 3, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 1, m 0, m 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 1, p 0, m 3, m 3, p 2, p 1, p 1, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, p 1, p 0, m 3, m 3, p 2, m 1, m 1, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 0, m 3, m 3, p 2, m 1, m 1, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 1, p 0, m 3, p 2, p 1, p 1, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 2 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, p 1, p 0, m 3, p 2, m 1, m 1, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 2 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 0, m 3, p 2, m 1, m 1, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 2 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 0, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 0, p 1, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 2 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 0, m 1, m 1, m 0, m 2, p 1, m 3, m 3, p 2, p 1, m 3], [.flype 9 2 4 false, .flype 5 4 6
    true, .fixed 4 [.cycle 3, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid
    0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 0, m 1, m 1, m 0, m 2, p 1, m 3, p 2, p 1, m 3, m 3], [.flype 0 4 6 true, .fixed 4
    [.cycle 3, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed
    4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, p 2, m 1, p 3, p 3, m 2, m 1, m 1, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 3 2 5 false, .fixed 4 [.cycle
    13, .braid 0 0 0], .flype 7 2 4 true, .fixed 4 [.cycle 3, .exposeCycle 2], .fixed 4 [.cycle 0,
    .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle
    10, .cancel 0 3]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths2_checked : checkReplayTableFor shorteningTarget paths2 = true := by
  decide +kernel

private def paths3 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, m 1, m 0, m 0, m 2, p 1, m 3, m 3, p 2, p 1, p 1, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, p 2, m 1, p 3, m 2, m 1, m 1, p 3, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0],
    .flype 7 2 4 true, .fixed 4 [.cycle 3, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 3], .fixed 4
    [.cycle 2, .braid 0 0 1], .fixed 4 [.cycle 10, .braid 0 0 2], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, m 2, p 1, m 3, p 2, p 1, p 1, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 2 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, m 1, p 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, m 1, p 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 9, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 1 1 1],
    .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 2 3], .fixed 4 [.cycle 1, .braid 0 0 3],
    .trim 1 false]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, p 1, m 2, p 1, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, m 1, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, m 1, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .exposeCycle 2], .fixed 4 [.cycle 0, .braid 2 2 2],
    .fixed 4 [.cycle 2, .braid 0 2 2], .fixed 4 [.cycle 4, .braid 0 1 2], .fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, m 0, m 0, p 1, m 2, p 1, m 3, p 2, p 1, m 3, m 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 10, .braid 0 2 2], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, m 1, m 1, p 2, m 1, p 3, p 3, m 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, m 0, m 1, m 1, p 2, m 1, p 3, m 2, p 3, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 2, p 1, m 3, m 3, p 2, m 1, m 1, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 3, m 3, p 2, m 1, m 1, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, p 2, m 1, m 1, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 2, p 1, m 3, p 2, m 1, m 1, m 3, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths3_checked : checkReplayTableFor shorteningTarget paths3 = true := by
  decide +kernel

private def paths4 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 1, m 1, m 3, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 1, m 1, m 3, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 3, p 2, m 1, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, p 2, m 1, m 3, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths4_checked : checkReplayTableFor shorteningTarget paths4 = true := by
  decide +kernel

def profile : List Nat := [5, 4, 2, 3]

def kept : List (List Nat) := [
  [0, 0, 1, 0, 1, 0, 2, 1, 0, 3, 3, 2, 1, 3],
  [0, 0, 1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 3],
  [0, 0, 1, 0, 1, 0, 2, 1, 0, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 0, 1, 1, 0, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 1, 0, 0, 1, 2, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 1, 0, 0, 1, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 1, 0, 0, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 1, 0, 0, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 1, 0, 0, 1, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 1, 0, 0, 1, 2, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 1, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 1, 0, 0, 2, 1, 0, 1, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 0, 2, 1, 0, 1, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 2, 1, 0, 3, 3, 2, 1, 1, 3],
  [0, 0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 1, 3, 3],
  [0, 0, 0, 1, 0, 2, 1, 0, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 2, 1, 1, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 1, 1, 3, 3],
  [0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 1, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 1, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 1, 1, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 1, 1, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 1, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 1, 3, 3],
  [0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0 ++ paths1 ++ paths2 ++ paths3 ++ paths4

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  simp only [paths, checkReplayTableFor_append, paths0_checked, paths1_checked, paths2_checked, paths3_checked, paths4_checked]
  rfl

def replayCodes : List (List Nat × List Nat) := [
  ([0, 0, 1, 0, 1, 0, 2, 1, 0, 3, 3, 2, 1, 3], [21370174902919, 21652604439400, 21652647421159]),
  ([0, 0, 1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 3], [22709100112903, 22740481172512, 22740524154271]),
  ([0, 0, 1, 0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 3], [22027401125542, 22027449538351]),
  ([0, 0, 1, 0, 0, 1, 1, 0, 2, 1, 3, 2, 3, 3], [22780546556158, 22780594968967]),
  ([0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 3, 3, 2, 3], [19733015226502, 22027314054430, 22027319362279]),
  ([0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 3, 2, 3, 3], [19984063703374, 22780459485046, 22780464792895]),
  ([0, 0, 1, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3], [18855909568630, 18855952615270, 19138381620310,
    19138381620391, 19138382151751, 19138382151832, 19138386927511, 21370273317838, 21652702795270,
    21652702854319, 21652702854400]),
  ([0, 0, 1, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3], [19887997751326, 19888040797966, 19919421326134,
    19919421326215, 19919421857575, 19919421857656, 19919426633335, 22709198527822, 22740579528382,
    22740579587431, 22740579587512]),
  ([0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 3], [19733497755166, 19733497755247]),
  ([0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3], [19984546232038, 19984546232119]),
  ([0, 0, 0, 1, 0, 2, 1, 0, 3, 3, 2, 1, 1, 3], [21297242822302, 21611053411102, 21611058194071,
    21611058200632]),
  ([0, 0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 1, 3, 3], [22701254674438, 22736122511158, 22736127294127,
    22736127300688]),
  ([0, 0, 0, 1, 0, 2, 1, 0, 1, 3, 3, 2, 1, 3], [21652684373278]),
  ([0, 0, 0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 3, 3], [22740561106390]),
  ([0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 3, 3, 2, 3], [22027746208384]),
  ([0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 3, 2, 3, 3], [22780891639000]),
  ([0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 3, 2, 1, 3], [21370273337359]),
  ([0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 1, 3, 3], [22709198547343]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 2, 1, 1, 3], [19072259082118, 19072259082847, 21297253745638,
    21297253746367]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 1, 1, 3, 3], [19912186702270, 19912186702999, 22701265597774,
    22701265598503]),
  ([0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 3, 2, 1, 3], [19138383097102, 19138383097831, 21370273739038,
    21370273739767]),
  ([0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 2, 1, 3, 3], [19919422802926, 19919422803655, 22709198949022,
    22709198949751]),
  ([0, 0, 0, 1, 0, 0, 1, 1, 2, 1, 3, 3, 2, 3], [19733499231958, 19733499232687, 22027453679638,
    22027453680367]),
  ([0, 0, 0, 1, 0, 0, 1, 1, 2, 1, 3, 2, 3, 3], [19984547708830, 19984547709559, 22780599110254,
    22780599110983]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 1, 3], [21611063815390, 21611064287782, 21611064353392]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 1, 3, 3], [22736132915446, 22736133387838, 22736133453448]),
  ([0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 1, 3], [21652746327343]),
  ([0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 3], [22740623060455])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5423
