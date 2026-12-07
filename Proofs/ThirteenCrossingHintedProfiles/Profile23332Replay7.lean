import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay23332_7 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, p 2, m 1, p 3, p 2, p 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 4, .exposeCycle 1, .cycle 2, .insert 1 .positive, .cycle 13, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 2, .insert 4 .negative, .cycle 2, .exposeCycle 1, .cycle 10,
      .insert 3 .negative, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0], .flype 0 2 13 false, .fixed
      5 [.insert 4 .negative, .cycle 1, .cancel 0 0, .insert 3 .negative, .cycle 7, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle
      2, .cancel 0 0, .cycle 12, .insert 3 .negative, .insert 4 .positive, .cycle 1, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 23, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .cycle 30, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 26, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 30, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 38, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      34, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .cancel 0 0, .cycle 40, .cancel 0 0,
      .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 4 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 38, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38,
      .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 29, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 37, .exposeCycle 1, .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31,
      .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 25,
      .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 30, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 27, .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle
      1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 4,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 38, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 4, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 34, .cancel 0 0, .cycle 40,
      .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 3,
      .braid 0 0 0, .cycle 32, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 3, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .braid 0 0 0, .cycle 32, .exposeCycle 1, .cycle 2, .exposeCycle 1,
      .cycle 30, .braid 0 0 0, .cycle 30, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 4,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 30, .braid 0 0 0,
      .cycle 2, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 36, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 3, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 37, .exposeCycle 1, .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 6],
      .trim 38 false, .fixed 4 [.cycle 37, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0
      0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0
      0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 28, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 31, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 34, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 35,
      .cancel 0 0, .cycle 33, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle
      32, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .cycle 34, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel
      0 0, .cycle 25, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 28, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .insert 3
      .negative, .cycle 26, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23,
      .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 22, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 25, .exposeCycle 1, .cycle 28, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 27,
      .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 3 .negative, .cycle 20,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 22, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 20, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle
      21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0, .insert 3 .negative, .cycle 14,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 15, .cancel 0 0, .cycle 15, .cancel 0 0,
      .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, p 1, p 3, p 2, m 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12,
      .exposeCycle 1, .braid 0 0 6], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay23332_7_checked : checkDetectionReplayTable replay23332_7 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
