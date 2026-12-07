import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_2 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, p 4, m 3, p 2, m 1, m 3, p 4, m 3, p 2, m 3],
    [.fixed 5 [.cycle 3, .exposeCycle 1, .cycle 2, .insert 2 .positive, .cycle 13, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 4, .insert 4 .negative, .cycle 2, .insert 3 .negative, .cycle 11,
      .insert 4 .negative, .cycle 9, .insert 4 .negative, .cycle 2, .braid 0 0 0, .cycle 20,
      .exposeCycle 1, .cycle 3, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 23,
      .exposeCycle 1, .cycle 22, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 24, .exposeCycle 1,
      .cycle 22, .braid 0 0 0, .cycle 7, .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 4, .exposeCycle 1,
      .cycle 23, .exposeCycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert
      4 .negative, .cycle 5, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 4, .cancel 0 0, .cycle 28, .cancel
      0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 22, .cancel 0 0, .exposeCycle 1,
      .cycle 19, .insert 1 .negative, .cycle 18, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cancel 0 0, .cycle 16, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 19, .insert 1
      .negative, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 28, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle
      27, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 27, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0
      0, .cycle 2, .cancel 0 0, .cycle 30, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 32, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 31, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 36, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 35,
      .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32,
      .cancel 0 0, .cycle 1], .trim 30 true, .fixed 4 [.insert 3 .positive, .cycle 1, .insert 2
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 34, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle
      33, .cancel 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 29,
      .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21,
      .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 5, .exposeCycle 1, .cycle 16, .exposeCycle 1,
      .insert 1 .positive, .cycle 18, .braid 0 0 0, .cycle 19, .exposeCycle 1, .cycle 18, .exposeCycle
      1, .cycle 17, .exposeCycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 3,
      .exposeCycle 1, .insert 1 .positive, .cycle 24, .braid 0 0 0, .cycle 25, .exposeCycle 1, .cycle
      25, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 30, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .insert
      2 .negative, .cycle 1, .insert 3 .negative, .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 18, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 23,
      .cancel 0 0, .cycle 21, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle
      20, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 26, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle
      25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 4], .trim 21 true, .fixed 3 [.cycle 20, .cancel
      0 0, .cycle 18, .cancel 0 0, .cycle 16, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 18, .cancel 0 0, .insert 0 .positive, .cycle 1,
      .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .exposeCycle 1,
      .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21,
      .exposeCycle 1, .braid 0 0 0, .cycle 20, .cancel 0 0, .insert 0 .positive, .cycle 1, .braid 0 0
      0, .cycle 21, .cancel 0 0, .cycle 22, .cancel 0 0, .cycle 20, .cancel 0 0, .cycle 7, .cancel 0
      0, .cycle 13, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 18, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 20, .cancel 0 0, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 18, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 20,
      .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 20, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .negative, .cycle 20,
      .exposeCycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0, .cycle 20, .cancel 0 0, .cycle 18, .cancel
      0 0, .cycle 11, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 12, .cancel
      0 0, .cycle 14], .flype 0 2 5 false, .fixed 3 [.cycle 5, .insert 1 .positive, .cycle 11, .braid
      0 0 0, .cycle 4, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 10, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 20, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .cancel 0 0, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 19,
      .cancel 0 0, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .cancel 0 0, .cycle 20, .cancel 0 0, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 19, .cancel 0 0, .cycle 20, .cancel 0 0,
      .cycle 18, .cancel 0 0, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 19, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 6, .cancel 0 0, .cycle 18,
      .cancel 0 0, .cycle 16, .cancel 0 0, .braid 0 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 18, .cancel 0 0, .cycle 18, .cancel 0 0, .cycle
      13, .cancel 0 0, .cycle 14, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 1, .braid 0 0 0, .cycle 13, .cancel 0 0, .cycle 14, .cancel 0 0, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 13, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 13, .exposeCycle 1, .braid 0 0 0, .cycle 15, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 13, .exposeCycle 1, .braid 0 0 0, .cycle 15, .cancel 0 0, .cycle 14,
      .cancel 0 0, .cycle 12, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2], .trim 10 false, .fixed 2
      [.cycle 9, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 10, .braid 0
      0 0, .cycle 11, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 10,
      .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7,
      .cancel 0 0, .cycle 7, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_2_checked : checkDetectionReplayTable replay22342_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
