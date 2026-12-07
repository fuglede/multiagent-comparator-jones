import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay23332_11 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 1, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.cycle 4, .exposeCycle 1, .cycle 2, .insert 1 .positive, .cycle 13, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 3, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 11,
      .insert 2 .positive, .cycle 15, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 1, .exposeCycle 1,
      .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 19, .insert 3 .positive,
      .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 26, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .cycle 25, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 22, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 25, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 28, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 37, .exposeCycle 1, .cycle 34, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 37, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      30, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34,
      .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .insert 4 .positive, .cycle 1,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 34, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0,
      .cycle 32, .cancel 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle 28, .cancel 0 0, .insert 3 .positive, .cycle 1,
      .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 30, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 32,
      .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 21, .cancel 0 0, .insert 4
      .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .cycle 30, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 26, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 37, .exposeCycle 1, .cycle 34, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 31, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel
      0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 10, .braid 0 0 0, .cycle 28,
      .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 3, .exposeCycle 1, .exposeCycle 1, .cycle 25,
      .braid 0 0 0, .cycle 28, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 26, .braid 0 0 0,
      .cycle 26, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 4, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 26, .braid 0 0 0, .cycle 2, .insert 2
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 32, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 30,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .cycle 30, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 6], .trim 34 false, .fixed 4
      [.cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0,
      .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .insert 0 .negative,
      .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative,
      .cycle 20, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .cycle 26, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 24,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel
      0 0, .cycle 17, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 24, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .cycle 26, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle
      23, .cancel 0 0, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 24, .cancel 0 0, .cycle 25,
      .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 24,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 26, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle
      25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .insert 3 .negative, .cycle 18,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 17,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 17, .exposeCycle 1, .cycle 20, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 18, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 19,
      .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .insert 3 .negative, .cycle 12,
      .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0, .cycle 9, .cancel 0 0]]),
   ([p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 1, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 10, .braid 0
      0 1, .cycle 2, .braid 1 1 7], .trim 1 true]),
   ([p 0, m 1, p 0, p 2, m 1, p 2, p 1, m 3, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7],
      .trim 1 true]),
   ([p 0, m 1, p 0, p 2, m 1, p 2, p 1, m 3, p 4, m 3, p 2, p 4, m 3],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7],
      .trim 1 true]),
   ([p 0, m 1, p 0, p 2, m 1, p 2, p 1, p 3, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7],
      .trim 1 true]),
   ([p 0, m 1, p 0, p 2, m 1, p 2, p 1, m 3, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7],
      .trim 1 true]),
   ([p 0, m 1, p 0, m 2, p 1, m 4, m 3, p 2, m 1, p 2, p 3, m 4, p 3],
    [.fixed 5 [.exposeCycle 5, .cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0,
      .cycle 10, .braid 0 0 1, .cycle 2, .braid 1 1 7], .trim 1 true]),
   ([p 0, m 1, p 0, p 2, p 1, m 4, p 3, p 2, m 1, p 2, m 3, m 4, p 3],
    [.fixed 5 [.cycle 10, .braid 0 0 0, .cycle 7, .braid 1 1 4], .exchange 1 8 false, .fixed 5
      [.braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, m 1, p 0, p 2, p 1, p 4, m 3, p 2, m 1, p 2, m 3, p 4, m 3],
    [.fixed 5 [.exposeCycle 5, .cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0,
      .cycle 10, .braid 0 0 1, .cycle 2, .braid 1 1 7], .trim 1 true]),
   ([p 0, m 1, p 0, p 2, m 1, p 2, p 1, p 4, m 3, p 2, m 3, p 4, m 3],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7],
      .trim 1 true]),
   ([p 0, m 1, p 0, m 1, m 4, p 3, p 2, m 4, p 3, m 2, p 1, p 3, p 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 5, .cycle 4, .braid 0 0 0, .cycle 7,
      .braid 0 0 4, .cycle 6, .braid 0 0 1, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, m 4, p 3, m 2, p 3, p 2, p 1, m 4, p 3, p 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 4, .braid 0 0 0, .cycle 9, .exposeCycle 4,
      .cycle 3, .braid 0 0 1, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 3, p 2, m 4, p 3, m 2, p 1, p 3, p 2, m 4],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 5, .cycle 4, .braid 0 0 0, .cycle 7, .braid 0 0 4, .cycle
      6, .braid 0 0 1, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 3, m 2, p 3, p 2, p 1, m 4, p 3, p 2, m 4],
    [.fixed 5 [.exposeCycle 4, .cycle 4, .braid 0 0 0, .cycle 9, .exposeCycle 4, .cycle 3, .braid 0 0
      1, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay23332_11_checked : checkDetectionReplayTable replay23332_11 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
