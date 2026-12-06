import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay42223_16 : ShorteningTable 5 :=
  [([p 0, p 0, p 0, m 1, p 0, p 2, m 1, p 3, m 2, m 4, m 4, p 3, m 4],
    [.fixed 5 [.cycle 5, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 17,
      .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 15, .exposeCycle 1,
      .braid 0 0 0, .cycle 10, .insert 3 .negative, .cycle 18, .exposeCycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 20, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 27, .braid 0 0 0, .cycle 28,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25,
      .exposeCycle 1, .braid 0 0 0, .cycle 27, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 34, .cancel 0 0, .insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 42, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1,
      .insert 4 .negative, .cycle 50, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 58, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 66, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 67, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 65, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 67, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      67, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 65,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 65, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 65, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 65, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 65, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 63, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 66, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 70, .exposeCycle 1, .cycle 73, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 71, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 72, .cancel 0 0, .cycle 70, .cancel 0 0, .insert 4 .negative, .cycle 66,
      .cancel 0 0, .cycle 68, .cancel 0 0, .cycle 66, .cancel 0 0, .cycle 64, .cancel 0 0, .cycle 62,
      .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 66, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 67, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 65, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 65, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 65, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      62, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 65,
      .exposeCycle 1, .cycle 69, .exposeCycle 1, .cycle 69, .exposeCycle 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 66, .exposeCycle 1, .cycle 69, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 67, .exposeCycle 1, .braid 0 0 0,
      .cycle 5, .cancel 0 0, .cycle 68, .cancel 0 0, .cycle 66, .cancel 0 0, .cycle 64, .cancel 0 0,
      .cycle 62, .cancel 0 0, .insert 4 .negative, .cycle 53, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 61, .exposeCycle 1, .cycle 61,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 58,
      .exposeCycle 1, .cycle 61, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 59, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 60, .cancel 0 0, .cycle
      58, .cancel 0 0, .cycle 56, .cancel 0 0, .cycle 54, .cancel 0 0, .insert 4 .negative, .cycle 45,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 49, .exposeCycle
      1, .cycle 53, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 50, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 51, .exposeCycle 1, .braid 0 0 0, .cycle 5,
      .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46,
      .cancel 0 0, .insert 4 .negative, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 42,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle
      42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 4 .negative, .cycle 34,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 30, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 36, .cancel 0 0, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 34, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      35, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle
      30, .cancel 0 0, .cycle 7], .trim 28 true, .fixed 4 [.cycle 27, .cancel 0 0, .cycle 25, .cancel
      0 0, .cycle 23, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 26, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 26, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert
      0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid
      0 0 0, .cycle 3, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 30, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 38,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 40, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 36, .insert 2 .positive, .cycle 1, .insert
      1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 44, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 46, .exposeCycle 1,
      .cycle 43, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 42, .insert 2 .positive, .cycle
      1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 50, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 52,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 47, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 49, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 51, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 49, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 49, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 51, .cancel 0 0, .cycle 51, .cancel 0 0, .cycle 49, .cancel 0 0, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 47, .cancel 0 0, .cycle 49,
      .cancel 0 0, .cycle 47, .cancel 0 0, .cycle 45, .cancel 0 0, .insert 3 .positive, .cycle 1,
      .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 48,
      .cancel 0 0, .cycle 49, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle
      1, .insert 0 .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 50,
      .exposeCycle 1, .braid 0 0 0, .cycle 48, .cancel 0 0, .cycle 51, .cancel 0 0, .insert 0
      .positive, .cycle 1, .braid 0 0 0, .cycle 47, .cancel 0 0, .cycle 49, .cancel 0 0, .cycle 47,
      .cancel 0 0, .cycle 41, .cancel 0 0, .cycle 43, .cancel 0 0, .cycle 41, .cancel 0 0, .cycle 35,
      .cancel 0 0, .cycle 37, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 31,
      .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 23, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0,
      .cycle 2, .cancel 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 15, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 13, .exposeCycle 1, .cycle 10, .braid 0 0 0, .cycle
      2, .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 4, m 4, p 3, m 4],
    [.flype 0 3 4 true, .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 6, .cycle 12, .braid
      0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay42223_16_checked : checkDetectionReplayTable replay42223_16 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
