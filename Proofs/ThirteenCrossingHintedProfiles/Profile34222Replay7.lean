import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay34222_7 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, p 2, m 1, m 1, p 0, m 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 7, .exposeCycle 1, .braid 0 0
      2, .cycle 1, .braid 0 0 2, .cycle 4, .braid 0 0 1, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, p 1, p 2, m 1, m 1, p 0, m 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 6, .exposeCycle 1, .braid 0 0
      3, .cycle 1, .braid 0 0 3, .cycle 5, .braid 0 0 1, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 1, m 0, m 4, p 3, p 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.exposeCycle 6, .exposeCycle 6], .flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle
      2, .cycle 1, .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 1, m 0, p 4, m 3, m 2, p 1, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 6, .exposeCycle 6, .exposeCycle 8], .flype 0 2 5 true, .fixed 5 [.cycle
      4, .exposeCycle 2, .exposeCycle 3, .cycle 1, .braid 0 0 4, .cycle 2, .braid 0 0 3, .cycle 1,
      .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 1, m 0, p 4, m 3, p 2, p 1, p 4, m 3, m 2],
    [.fixed 5 [.cycle 3, .insert 0 .negative, .cycle 13, .braid 0 0 0, .cycle 5, .insert 0 .negative,
      .cycle 15, .braid 0 0 0, .cycle 5, .insert 0 .negative, .cycle 17, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .cycle 3, .insert 3 .positive, .cycle 1, .exposeCycle 1, .insert 4 .positive,
      .cycle 6, .insert 3 .negative, .cycle 21, .braid 0 0 0, .insert 4 .negative, .cycle 1,
      .exposeCycle 1, .cycle 22, .cancel 0 0, .cycle 1, .insert 3 .negative, .cycle 23, .braid 0 0 0,
      .cycle 1, .insert 4 .positive, .cycle 26, .exposeCycle 1, .cycle 25, .cancel 0 0, .insert 4
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 0 .negative, .cycle 30, .cancel 0 0, .insert 4 .negative, .cycle 1,
      .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 0 .negative, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 38, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .cancel 0 0, .insert 4 .negative, .cycle 1,
      .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 0 .negative, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 46, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 49,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      42, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 47, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 47,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 47, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 45, .cancel 0 0, .cycle 48, .cancel 0 0, .insert 1 .negative, .cycle
      1, .insert 0 .negative, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47,
      .exposeCycle 1, .braid 0 0 0, .cycle 44, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 45, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle
      44, .cancel 0 0, .cycle 42, .cancel 0 0, .insert 4 .negative, .cycle 1, .insert 3 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative,
      .cycle 46, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0,
      .cycle 42, .cancel 0 0, .insert 0 .negative, .cycle 38, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 37, .cancel 0 0, .cycle 40, .cancel 0 0, .insert 3
      .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0
      .negative, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 42, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 39, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel
      0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 0 .negative, .cycle 34,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .cancel 0 0, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 3, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 41, .exposeCycle 1, .cycle 38, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 39, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 37, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle
      36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 1], .trim 32 false, .fixed 4 [.insert 0
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 37, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 42, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 39, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 44, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 42, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 43, .cancel 0 0, .cycle 41, .cancel 0 0, .cycle 36, .insert 1
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 42, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 41, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 43, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 41, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 43, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .cycle 44, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 42, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 43, .cancel 0 0, .cycle
      41, .cancel 0 0, .cycle 39, .cancel 0 0, .insert 3 .positive, .cycle 36, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 37, .cancel 0 0, .cycle 37, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0,
      .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 3 .positive, .cycle 32, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle
      35, .exposeCycle 1, .cycle 38, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 36, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 37, .cancel 0 0, .cycle
      35, .cancel 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 32, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 30, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle
      31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 22, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 24, .exposeCycle 1,
      .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 2
      .positive, .cycle 1, .insert 3 .positive, .cycle 22, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle
      21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 4, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      1, .cancel 0 0, .cycle 5, .cancel 0 0]]),
   ([p 0, p 0, m 1, m 1, m 1, m 0, m 3, m 2, p 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.exposeCycle 6, .exposeCycle 8], .flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle
      2, .exposeCycle 3, .cycle 1, .braid 0 0 4, .cycle 2, .braid 0 0 3, .cycle 1, .braid 0 0 3,
      .cycle 1, .braid 0 0 3, .cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      6], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay34222_7_checked : checkDetectionReplayTable replay34222_7 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
