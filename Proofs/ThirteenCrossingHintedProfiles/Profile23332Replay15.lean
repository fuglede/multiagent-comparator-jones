import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay23332_15 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 1, m 2, p 3, m 2, p 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 5, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 2, .insert 1 .positive, .cycle 15, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 2,
      .exposeCycle 1, .insert 3 .negative, .cycle 3, .exposeCycle 1, .cycle 15, .exposeCycle 1, .cycle
      15, .exposeCycle 1, .cycle 2, .exposeCycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 17, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 26, .cancel 0 0,
      .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 34, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 33, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert
      2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 42,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 41, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 41, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 41, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0
      0, .cycle 38, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert
      2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 37, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle
      45, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 42, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle
      44, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert
      4 .negative, .cycle 34, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 38, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 35,
      .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle
      1, .insert 4 .negative, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 45, .exposeCycle 1,
      .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 42, .exposeCycle 1,
      .cycle 45, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 43,
      .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel
      0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 4 .negative, .cycle 34,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 30, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 36, .cancel 0 0, .insert
      3 .negative, .cycle 1, .insert 4 .negative, .cycle 34, .cancel 0 0, .cycle 36, .cancel 0 0,
      .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 7], .trim 28
      true, .fixed 4 [.cycle 27, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 30, .cancel 0 0, .cycle 31,
      .cancel 0 0, .cycle 29, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle
      1, .braid 0 0 0, .cycle 28, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 34, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 36, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 33, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0,
      .insert 0 .positive, .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .cancel
      0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .insert 0
      .positive, .cycle 23, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 25, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel
      0 0, .cycle 25, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 28, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 29,
      .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 21,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 23, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel
      0 0, .cycle 15, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel
      0 0]]),
   ([p 0, m 1, p 0, m 1, p 2, p 3, m 2, p 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 7, .braid 0 0 4, .cycle 6, .braid 0 0 1, .cycle 12,
      .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 2, p 4, p 3, m 2, p 1, m 2, p 3, p 4, m 3],
    [.fixed 5 [.exposeCycle 5, .cycle 4, .braid 0 0 0, .cycle 5, .braid 0 0 0], .flype 2 2 11 false,
      .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 4]]),
   ([p 0, m 1, p 0, m 1, p 2, p 3, m 2, p 1, m 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, m 1, p 0, m 1, p 2, p 3, m 2, p 1, m 2, p 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 5, .braid 0 0 0], .flype 2 2 11 false, .fixed 5 [.cycle
      11, .braid 0 0 0, .cycle 2, .cancel 0 4]]),
   ([p 0, m 1, p 0, m 1, p 3, p 2, p 1, m 4, p 3, p 2, m 4, p 3, m 2],
    [.fixed 5 [.exposeCycle 4, .cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8],
      .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 3, p 2, p 1, m 4, p 3, m 2, p 3, p 2, m 4],
    [.fixed 5 [.exposeCycle 4, .cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8],
      .trim 1 true]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 4, m 3, p 2, p 4, p 3, p 2],
    [.fixed 5 [.cycle 9, .exposeCycle 4, .cycle 12, .exposeCycle 2, .braid 1 1 1, .cycle 11, .braid 0
      0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 4, m 3, m 2, p 4, p 3, p 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 4, m 3, p 2, p 4, m 3, p 2],
    [.fixed 5 [.cycle 5, .braid 1 1 1, .cycle 5, .braid 0 0 6], .exchange 1 10 false, .fixed 5
      [.braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 4, m 3, m 2, p 4, m 3, p 2],
    [.fixed 5 [.cycle 5, .braid 1 1 1, .cycle 5, .braid 0 0 6], .exchange 1 10 false, .fixed 5
      [.braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 4, m 3, p 2, p 4, p 3, m 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 6, .exposeCycle 7, .cycle 6,
      .braid 0 0 1], .flype 3 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 4, m 3, p 2, p 4, m 3, m 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 4, p 3, m 2, p 1, m 2, p 3, p 4, m 3, p 2],
    [.fixed 5 [.cycle 9, .braid 0 0 0, .cycle 4, .braid 4 4 7, .braid 0 0 0, .cycle 9, .braid 0 0 1],
      .flype 3 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, p 3, m 2, p 1, m 2, p 3, p 4, m 3, p 2, p 4],
    [.fixed 5 [.exposeCycle 4, .cycle 7, .braid 0 0 0, .cycle 6, .exposeCycle 7, .cycle 6, .braid 0 0
      1], .flype 3 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, p 4, m 3, p 4, p 3, p 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0], .flype 12 2 3
      false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, m 3, m 2, p 4, m 3, p 4, p 3, p 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0], .flype 12 2 3
      false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay23332_15_checked : checkDetectionReplayTable replay23332_15 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
