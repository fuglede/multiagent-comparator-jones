import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def reversed23332_1 : ShorteningTable 5 :=
  [([m 3, p 4, p 2, m 3, p 4, p 1, p 2, m 3, m 1, p 2, p 0, m 1, p 0],
    [.fixed 5 [.cycle 7, .insert 1 .negative, .cycle 13, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cancel 0 0, .cycle 3, .insert 0 .negative, .cycle 13, .braid 0 0 0, .braid 0 0 0, .cycle 14,
      .exposeCycle 1, .cycle 3, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 17,
      .exposeCycle 1, .cycle 16, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 18, .exposeCycle 1,
      .cycle 16, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cancel 0 0, .cycle
      14, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cancel 0 0, .cycle 16, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 21, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 28, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 30,
      .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive,
      .cycle 1, .insert 4 .positive, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 28, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 3 .positive, .cycle 1,
      .insert 4 .positive, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31,
      .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28,
      .cancel 0 0, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 30, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive,
      .cycle 36, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 37, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .braid 0
      0 0, .cycle 2, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 1,
      .insert 4 .positive, .cycle 40, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 39, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 39,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 41, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      39, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 3 .positive,
      .cycle 1, .insert 4 .positive, .cycle 44, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44,
      .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 34, .braid 0 0 0, .cycle 38,
      .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 36, .braid 0 0 0, .cycle 37, .exposeCycle 1,
      .exposeCycle 1, .cycle 3, .exposeCycle 1, .cycle 37, .exposeCycle 1, .cycle 36, .braid 0 0 0,
      .cycle 2, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 41, .exposeCycle 1,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1,
      .braid 0 0 0, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1,
      .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 42, .exposeCycle 1, .cycle 2, .exposeCycle 1,
      .cycle 40, .braid 0 0 0, .cycle 41, .exposeCycle 1, .exposeCycle 1, .cycle 3, .exposeCycle 1,
      .cycle 41, .exposeCycle 1, .cycle 40, .braid 0 0 0, .cycle 2, .insert 2 .negative, .cycle 1,
      .insert 1 .negative, .cycle 45, .exposeCycle 1, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 41, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 22, .braid 0 0 0, .cycle 46,
      .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 44, .braid 0 0 0, .cycle 45, .exposeCycle 1,
      .exposeCycle 1, .cycle 3, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 44, .braid 0 0 0,
      .cycle 2, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 49, .exposeCycle 1,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1,
      .braid 0 0 0, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1,
      .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44,
      .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40], .flype 0 2 22 false, .fixed 5 [.cycle 22,
      .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 21, .braid 0 0 0, .cycle 50,
      .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 48, .braid 0 0 0, .cycle 6, .braid 0 0 0,
      .cycle 50, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 48, .braid 0 0 0, .cycle 48,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 1, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle
      45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 42, .exposeCycle 1, .cycle
      45, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1,
      .braid 0 0 0, .cycle 16, .braid 0 0 0, .cycle 46, .exposeCycle 1, .cycle 2, .exposeCycle 1,
      .cycle 44, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 46, .exposeCycle 1, .cycle 2,
      .exposeCycle 1, .cycle 44, .braid 0 0 0, .cycle 44, .exposeCycle 1, .cycle 45, .exposeCycle 1,
      .cycle 1, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 41, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 38, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 6, .braid 0 0 0,
      .cycle 42, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 40, .braid 0 0 0, .cycle 6, .braid 0
      0 0, .cycle 42, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 40, .braid 0 0 0, .cycle 40,
      .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 1, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle
      37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle
      37, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1,
      .braid 0 0 0, .cycle 13, .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 44, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 43, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 43,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 43, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 43, .cancel 0 0, .cycle 46,
      .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0, .insert 1 .negative, .cycle 1,
      .insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 39, .cancel 0 0, .cycle 42, .cancel 0 0,
      .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0
      .negative, .cycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 35,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 35, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle
      34, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 1, .braid 0 0 0,
      .cycle 31, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0,
      .cycle 28, .cancel 0 0, .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 32, .cancel 0 0,
      .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 0 .negative, .cycle 1, .braid 0 0 0,
      .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28,
      .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative,
      .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0,
      .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 30,
      .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 2,
      .cancel 0 0, .cycle 20, .cancel 0 0, .cycle 18, .exposeCycle 1, .cycle 15, .braid 0 0 0, .cycle
      2, .cancel 0 0, .cycle 16], .trim 16 true, .fixed 4 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle
      4, .insert 1 .negative, .cycle 14, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cancel 0 0, .cycle
      1, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem reversed23332_1_checked : checkDetectionReplayTable reversed23332_1 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
