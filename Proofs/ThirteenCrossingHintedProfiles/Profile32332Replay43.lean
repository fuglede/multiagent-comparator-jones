import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_43 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, p 3, p 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, p 3, p 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 2, m 1, m 3, p 2, m 3, m 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 9, .insert 2 .negative, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      9, .insert 2 .negative, .cycle 13, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 17, .braid 0 0 0, .cycle
      17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 15, .exposeCycle 1, .braid 0 0 0, .cycle 7,
      .insert 4 .positive, .cycle 4, .braid 0 0 0, .cycle 20, .exposeCycle 1, .cycle 18, .braid 0 0 0,
      .cycle 19, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle
      23, .braid 0 0 0, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .braid 0 0 0, .cycle 24, .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 30, .cancel 0 0,
      .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 4, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .cycle 38, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle
      1, .cycle 41, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 34, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 39, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 39, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      39, .cancel 0 0, .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 4, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 49, .exposeCycle 1, .cycle 46, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 45, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 42, .cancel 0 0, .cycle 48, .cancel 0 0,
      .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0 0, .cycle 44, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .cancel 0 0, .cycle 48,
      .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0, .insert 4
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 0 .negative, .cycle 46, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle
      46, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0, .insert 0 .negative, .cycle 38,
      .cancel 0 0, .cycle 40, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle
      2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 36,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 37, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0,
      .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 0 .negative, .cycle 30, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 32,
      .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 2, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 32,
      .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 5,
      .braid 0 0 0, .cycle 2], .trim 24 false, .fixed 4 [.cycle 23, .cancel 0 0, .insert 0 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive,
      .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 26, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 25, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 30,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel
      0 0, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 28, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28,
      .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 34,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 35, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle
      31, .cancel 0 0, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2
      .positive, .cycle 1, .insert 3 .positive, .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 33, .exposeCycle 1, .cycle 36, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 34, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 35,
      .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 30,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 18,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .insert 2 .positive, .cycle 1,
      .insert 3 .positive, .cycle 20, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0,
      .cycle 17, .cancel 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 13, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, p 3, p 2, m 4, p 3, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, m 3, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, m 3, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 4, m 3, p 4, p 3, m 2, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 4, m 3, p 4, p 3, m 2, p 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, m 3, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 3, p 4, m 3, p 2, p 4, p 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, p 4, m 3, m 2, p 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, p 4, m 3, m 2, p 4, p 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 2, m 1, p 2, m 3, m 4, p 3, m 2, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0
      8], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, m 3, m 4, p 3, m 2, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, m 3, m 4, p 3, m 2, m 4, p 3],
    [.fixed 5 [.cycle 7, .braid 0 0 0, .cycle 4, .braid 0 0 7, .cycle 9, .braid 0 0 1, .cycle 2,
      .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 0, m 2, p 1, m 2, p 3, p 4, m 3, p 2, p 4, m 3],
    [.fixed 5 [.cycle 7, .braid 0 0 0, .cycle 4, .braid 0 0 7, .cycle 9, .braid 0 0 1, .cycle 3,
      .braid 0 0 0], .trim 1 false])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_43_checked : checkDetectionReplayTable replay32332_43 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
