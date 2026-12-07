import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_15 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, p 2, m 1, m 3, m 2, p 4, m 3, p 2, m 3, m 3, p 4],
    [.fixed 5 [.cycle 6, .exposeCycle 1, .cycle 2, .insert 2 .positive, .cycle 13, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 6, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 17, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 15,
      .exposeCycle 1, .braid 0 0 0, .cycle 13, .insert 4 .negative, .cycle 16, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .braid 0 0 0, .cycle 17, .exposeCycle 1, .exposeCycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 20, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 2, .exposeCycle 1,
      .cycle 25, .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 29, .braid
      0 0 0, .cycle 30, .exposeCycle 1, .exposeCycle 1, .cycle 28, .exposeCycle 1, .exposeCycle 1,
      .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0,
      .cycle 28, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 33, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 38,
      .cancel 0 0, .cycle 36, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle
      1, .insert 4 .negative, .cycle 36, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4
      .negative, .cycle 44, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 52,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 53, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 51, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 51, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 53, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 51, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      53, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 51,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 51, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 51, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 51, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 51, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 51, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 51, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 55, .exposeCycle 1, .cycle 59, .exposeCycle 1, .cycle 59,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 56,
      .exposeCycle 1, .cycle 59, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 57, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle
      56, .cancel 0 0, .cycle 54, .cancel 0 0, .cycle 47, .cancel 0 0, .cycle 50, .cancel 0 0, .cycle
      48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1,
      .insert 4 .negative, .cycle 48, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 49, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 47, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 44, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 51,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 48,
      .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 49, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 50, .cancel 0 0, .cycle
      48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .insert 4 .negative, .cycle 35,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle
      1, .cycle 43, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 40, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 5,
      .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36,
      .cancel 0 0, .insert 4 .negative, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 32, .exposeCycle 1, .cycle 35, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 4 .negative,
      .cycle 28, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .cancel 0 0, .cycle
      30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle
      5], .trim 22 true, .fixed 4 [.cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel
      0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle
      1, .insert 0 .positive, .cycle 20, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 20, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 28, .exposeCycle 1,
      .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 24, .insert 2 .positive, .cycle
      1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 34,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      33, .cancel 0 0, .cycle 33, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 34,
      .exposeCycle 1, .braid 0 0 0, .cycle 32, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel
      0 0, .cycle 31, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 34, .cancel 0 0, .insert 3 .positive,
      .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 40, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .exposeCycle 1, .cycle 42, .exposeCycle 1, .cycle 39, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 37, .cancel 0 0, .cycle 41, .cancel 0 0, .insert 0 .positive, .cycle 1,
      .braid 0 0 0, .cycle 37, .cancel 0 0, .cycle 39, .cancel 0 0, .cycle 37, .cancel 0 0, .cycle 31,
      .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 25, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle 27,
      .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .insert 1 .negative, .cycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0,
      .cycle 19, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 17,
      .exposeCycle 1, .exposeCycle 1, .cycle 1], .trim 17 true, .fixed 3 [.cycle 4, .braid 0 0 0,
      .cycle 16, .exposeCycle 1, .cycle 14, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .cycle 14, .exposeCycle 1, .cycle 1, .insert 1 .negative, .cycle 13,
      .braid 0 0 0, .cycle 4, .insert 1 .negative, .cycle 1, .cancel 0 0, .cycle 7, .cancel 0 0,
      .cycle 11, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 16, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 18, .cancel 0 0, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 16, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 18,
      .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 18, .exposeCycle 1,
      .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .exposeCycle 1,
      .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 15, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .negative, .cycle
      18, .exposeCycle 1, .braid 0 0 0, .cycle 19, .cancel 0 0, .cycle 18, .cancel 0 0, .cycle 16,
      .cancel 0 0, .cycle 9, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 10,
      .cancel 0 0, .cycle 12], .flype 0 2 5 false, .fixed 3 [.cycle 5, .insert 1 .positive, .cycle 9,
      .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 8, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 18, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 19, .exposeCycle 1, .braid 0 0
      0, .cycle 19, .cancel 0 0, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 17, .cancel 0 0,
      .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 17, .cancel 0 0, .cycle 18, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 1, .braid 0 0 0, .cycle 17, .cancel 0 0, .cycle 18, .cancel 0 0, .cycle 16,
      .cancel 0 0, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 17, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 15, .exposeCycle 1, .braid 0 0 0, .cycle 6, .cancel 0 0, .cycle 16, .cancel 0 0, .cycle
      14, .cancel 0 0, .cycle 7, .cancel 0 0, .cycle 10, .cancel 0 0, .cycle 8, .exposeCycle 1, .cycle
      8]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_15_checked : checkDetectionReplayTable replay22342_15 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
