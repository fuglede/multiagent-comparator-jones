import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay24322_1 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, p 1, p 4, m 3, p 2, p 1, p 1, m 2, p 4, m 3],
    [.fixed 5 [.exposeCycle 5, .cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0,
      .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, p 1, m 3, p 2, p 1, p 1, m 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0
      0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, p 2, p 1, p 3, p 2, m 1, m 1, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0
      0, .cycle 9, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 2, .braid 1 1 6], .trim 1 true]),
   ([p 0, m 1, p 0, p 2, p 1, p 3, p 2, m 1, m 1, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0
      0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, p 2, p 1, p 3, m 2, m 1, m 1, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0
      0, .cycle 2, .braid 0 3 3, .exposeCycle 3, .cycle 5, .braid 0 0 1, .cycle 11, .braid 0 0 0,
      .cycle 10, .exposeCycle 3, .exposeCycle 3, .cycle 2, .exposeCycle 2, .braid 1 1 5, .cycle 1,
      .braid 0 0 5], .trim 1 false]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, p 4, m 3, p 2, p 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 10, .exposeCycle 3, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 7,
      .braid 0 0 2, .cycle 2, .cancel 0 3]]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, p 4, m 3, p 2, p 1, p 4, m 3, m 2],
    [.fixed 5 [.cycle 5, .exposeCycle 1, .exposeCycle 1, .cycle 2, .insert 1 .positive, .cycle 13,
      .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 6, .insert 1 .positive, .cycle 13, .braid 0 0 0,
      .cycle 8, .braid 0 0 0, .cycle 14, .exposeCycle 1, .cycle 3, .insert 3 .positive, .cycle 1,
      .insert 2 .positive, .cycle 17, .exposeCycle 1, .cycle 16, .braid 0 0 0, .cycle 2, .braid 0 0 0,
      .cycle 18, .exposeCycle 1, .cycle 16, .braid 0 0 0, .cycle 18, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 15, .braid 0 0 0, .cycle 18, .cancel 0 0, .cycle 16, .cancel 0 0, .cycle
      13], .flype 13 2 3 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 15, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 17, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 26, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 28,
      .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative,
      .cycle 1, .insert 4 .negative, .cycle 30, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle
      33, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28,
      .cancel 0 0, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 26, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle
      24, .cancel 0 0, .cycle 22, .cancel 0 0, .cycle 3], .trim 20 true, .fixed 4 [.cycle 19, .cancel
      0 0, .cycle 17, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 20, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0, .cycle 21, .cancel 0
      0, .cycle 19, .cancel 0 0, .cycle 13, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 15,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 13, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 16, .exposeCycle 1, .braid 0
      0 0, .cycle 14, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel
      0 0]]),
   ([p 0, m 1, p 0, p 2, p 1, p 1, p 4, m 3, p 2, m 1, p 4, m 3, m 2],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .cycle 9, .exposeCycle 1, .cycle 2, .insert 2 .positive,
      .cycle 1, .cancel 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 2, .insert 1 .negative,
      .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .insert 0 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 4
      .positive, .cycle 18, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 17,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 17, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 18, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 26, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 26, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 34, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34,
      .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .insert 0 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 1,
      .insert 4 .positive, .cycle 32, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .positive, .cycle
      1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 38, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 38, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 41, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 49,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 46, .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle
      48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 35, .braid 0 0 0, .cycle
      2, .cancel 0 0, .cycle 40, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 37, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 42, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle
      44, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 33, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 36, .cancel 0 0,
      .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 16], .trim 28
      true, .fixed 4 [.cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle
      21, .cancel 0 0, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 0 .negative, .cycle 24, .cancel 0 0, .insert 3 .negative, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 3,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 30, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 27, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 23, .cancel 0
      0, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 0 .negative, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 30, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 32, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 31,
      .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .insert 0 .negative, .cycle 24,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 23, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle
      21, .cancel 0 0, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 0 .negative, .cycle 24, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle
      23, .cancel 0 0, .cycle 21, .cancel 0 0, .insert 0 .negative, .cycle 18, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 19, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel
      0 0, .cycle 15, .cancel 0 0, .insert 0 .negative, .cycle 12, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 13, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 11, .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0, .cycle 9, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, m 3, p 2, p 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 9, .exposeCycle 4, .cycle 2, .braid 0 1 2, .cycle 2, .braid 0 1 1, .cycle 7,
      .braid 0 0 2, .cycle 2, .cancel 0 3]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay24322_1_checked : checkDetectionReplayTable replay24322_1 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
