import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_13 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, p 2, m 1, m 3, m 3, m 2, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 9, .exposeCycle 1, .exposeCycle 3, .exposeCycle 3,
      .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 2, .braid 0 1 1, .cycle 7, .braid 0 0 2, .cycle
      2, .cancel 0 3]]),
   ([p 0, m 1, p 0, p 2, m 1, p 3, p 3, p 2, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 9, .exposeCycle 1, .exposeCycle 3, .exposeCycle 3,
      .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 2, .braid 0 1 1, .cycle 7, .braid 0 0 2, .cycle
      2, .cancel 0 3]]),
   ([p 0, m 1, p 0, p 2, m 1, p 2, m 3, m 3, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.cycle 5, .insert 3 .negative, .cycle 9, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 2, .insert 3 .negative, .cycle 1, .exposeCycle 1, .cancel 0 0, .cycle 7, .insert 3
      .positive, .cycle 15, .braid 0 0 0, .cycle 16, .exposeCycle 1, .insert 3 .positive, .cycle 17,
      .braid 0 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 24, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 26, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 35,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle
      1, .cycle 35, .exposeCycle 1, .cycle 35, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 28, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 32, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 40,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 43, .exposeCycle
      1, .cycle 43, .exposeCycle 1, .cycle 39, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 36, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle
      39, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .cancel 0 0, .cycle 42, .cancel 0 0,
      .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .insert 4 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 40, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 47, .exposeCycle 1,
      .cycle 44, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 41, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 43, .cancel 0 0, .insert 2 .positive, .cycle
      1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 51,
      .exposeCycle 1, .cycle 48, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 45, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 47, .cancel 0 0, .cycle 50, .cancel 0 0, .cycle 48,
      .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 39, .cancel 0 0, .cycle 42, .cancel 0 0, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 44, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 41, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel
      0 0, .cycle 42, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 40, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 39, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle
      38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 1], .trim 34 false, .fixed 4 [.insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 34, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .cycle 40, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 38, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 39, .cancel 0 0, .cycle
      37, .cancel 0 0, .cycle 35, .cancel 0 0, .insert 3 .negative, .cycle 32, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 33,
      .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .insert 3 .negative, .cycle 26,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25,
      .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 28, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 33,
      .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 25, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 28,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 34,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 25,
      .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25,
      .exposeCycle 1, .cycle 28, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle
      25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 3 .negative, .cycle 20, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 19, .exposeCycle 1, .cycle 22, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 20, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 21,
      .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0, .insert 3 .negative, .cycle 14,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 15, .cancel 0 0, .cycle 15, .cancel 0 0,
      .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0]]),
   ([p 0, m 1, p 0, p 2, m 1, m 3, m 2, p 4, m 3, p 2, m 3, p 4, p 3],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 5, .braid 0 0 0, .cycle 4, .exposeCycle 1,
      .exposeCycle 3, .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 9, .braid 0 0 2, .cycle 10,
      .cancel 0 2]]),
   ([p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 4, p 3, m 2, p 3, p 4, m 3],
    [.fixed 5 [.cycle 6, .exposeCycle 7, .cycle 4, .braid 0 0 0, .cycle 8, .exposeCycle 2, .braid 1 1
      1, .cycle 10, .braid 1 1 1, .cycle 9, .cancel 0 3]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_13_checked : checkDetectionReplayTable replay22342_13 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
