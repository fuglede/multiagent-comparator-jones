import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_0 : ShorteningTable 5 :=
  [([p 0, p 0, m 2, m 1, p 0, p 4, m 3, p 4, p 3, m 2, p 1, m 2, p 3],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 2 2 2], .flype 10 2 7 true, .fixed 5 [.cycle 6,
      .exposeCycle 2, .cycle 1, .braid 0 0 3, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, p 0, m 4, p 3, m 4, m 3, m 2, p 1, m 2, p 3],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 2 2 2], .flype 10 2 7 true, .fixed 5 [.cycle 6,
      .exposeCycle 2, .cycle 1, .braid 0 0 3, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 0, p 3, p 4, m 3, p 2, m 1, p 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, p 0, p 3, p 4, m 3, m 2, p 1, m 2, p 4, p 3],
    [.fixed 5 [.cycle 3, .braid 2 2 2], .flype 10 2 7 true, .fixed 5 [.cycle 6, .exposeCycle 2,
      .cycle 1, .braid 0 0 3, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, p 0, m 3, p 4, p 3, m 2, p 1, m 2, p 3, p 4],
    [.fixed 5 [.cycle 3, .braid 2 2 2], .flype 10 2 7 true, .fixed 5 [.cycle 6, .exposeCycle 2,
      .cycle 1, .braid 0 0 3, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, p 0, p 3, m 4, m 3, m 2, p 1, m 2, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 2 2 2], .flype 10 2 7 true, .fixed 5 [.cycle 6, .exposeCycle 2,
      .cycle 1, .braid 0 0 3, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 0, p 3, p 2, m 1, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 0, p 3, m 2, m 1, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 0, p 3, m 2, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, p 1, m 0, p 3, m 2, m 1, m 4, p 3, p 2, m 4, p 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 1, .exposeCycle 2, .cycle 1,
      .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, p 0, m 3, p 2, m 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 1, .exposeCycle 1, .cycle 8, .exposeCycle 1, .cycle 2, .insert 2 .positive,
      .cycle 13, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cancel 0 0, .cycle 6, .insert 2 .negative,
      .cycle 4, .insert 4 .negative, .cycle 6, .insert 4 .negative, .cycle 10, .exposeCycle 1, .insert
      3 .negative, .cycle 1, .insert 4 .negative, .cycle 2, .braid 0 0 0, .cycle 22, .exposeCycle 1,
      .cycle 3, .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 23,
      .exposeCycle 1, .cycle 22, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 24, .exposeCycle 1,
      .cycle 22, .braid 0 0 0, .cycle 7, .cancel 0 0, .cycle 22, .cancel 0 0, .cycle 20, .cancel 0 0,
      .cycle 18, .cancel 0 0, .cycle 16, .cancel 0 0], .flype 1 2 3 true, .fixed 5 [.cycle 14,
      .exposeCycle 1, .exposeCycle 1, .cycle 12, .exposeCycle 1, .cycle 13, .exposeCycle 1, .cycle 13,
      .exposeCycle 1, .cycle 2, .exposeCycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative,
      .cycle 15, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 24, .cancel 0 0, .insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 32, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1,
      .insert 4 .negative, .cycle 40, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 48, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 49, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 47, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 47, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 47,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .cancel 0 0,
      .cycle 50, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0,
      .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 43, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 51,
      .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 48, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 49, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle
      50, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .insert
      4 .negative, .cycle 40, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4
      .negative, .cycle 44, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 38, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 43,
      .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 44, .exposeCycle 1, .cycle 47, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0,
      .cycle 5, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0,
      .cycle 40, .cancel 0 0, .insert 4 .negative, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 39,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 36,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle
      36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 4 .negative, .cycle 28,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 24, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 30, .cancel 0 0, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 28, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle
      28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 7], .trim 22 true,
      .fixed 4 [.cycle 21, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 24, .cancel 0 0, .cycle 25, .cancel 0
      0, .cycle 23, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 1, .braid
      0 0 0, .cycle 22, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel
      0 0, .cycle 25, .cancel 0 0, .insert 0 .positive, .cycle 22, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 24, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 26, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 34,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 36, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle
      31, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 34, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 35, .cancel 0 0,
      .cycle 33, .cancel 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .cancel 0 0,
      .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 23, .cancel 0 0,
      .cycle 21, .cancel 0 0, .cycle 15, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 15, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel 0 0]]),
   ([p 0, p 0, p 2, m 1, m 0, m 3, p 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, m 0, m 3, m 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, p 1, p 0, m 2, m 1, p 4, m 3, p 4, p 3, m 2, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, m 0, p 2, m 1, m 3, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, p 1, p 0, m 2, m 1, m 3, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, m 0, p 2, m 1, p 3, p 4, m 3, m 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, p 1, p 0, m 2, m 1, p 3, p 4, m 3, m 2, p 4, p 3],
    [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_0_checked : checkDetectionReplayTable replay32332_0 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
