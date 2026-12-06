import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay24322_2 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, m 1, m 1, m 3, p 2, p 1, p 4, m 3, m 2, p 4],
    [.fixed 5 [.cycle 5, .exposeCycle 1, .cycle 2, .insert 1 .positive, .cycle 13, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 7, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 7, .braid
      0 0 0, .cycle 14, .exposeCycle 1, .cycle 3, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 17, .exposeCycle 1, .cycle 16, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 18,
      .exposeCycle 1, .cycle 16, .braid 0 0 0, .cycle 18, .braid 0 0 0, .cycle 18, .cancel 0 0, .cycle
      16, .cancel 0 0, .cycle 13], .flype 13 2 3 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle
      15, .braid 0 0 0, .cycle 3, .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 17, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 26, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .cancel 0 0,
      .cycle 28, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 30, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28,
      .cancel 0 0, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 26, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle
      24, .cancel 0 0, .cycle 22, .cancel 0 0, .cycle 3], .trim 20 true, .fixed 4 [.cycle 19, .cancel
      0 0, .cycle 17, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 20, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0,
      .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 13, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 13, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 15,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 13, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 16, .exposeCycle 1, .braid 0
      0 0, .cycle 14, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel
      0 0]]),
   ([p 0, m 1, p 0, p 2, p 1, p 1, m 3, p 2, m 1, p 4, m 3, m 2, p 4],
    [.fixed 5 [.cycle 3, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 6, .insert 2 .positive,
      .cycle 15, .braid 0 0 0, .cycle 16, .cancel 0 0, .cycle 13], .flype 13 2 3 true, .fixed 5
      [.cycle 2, .insert 0 .positive, .cycle 15, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 4,
      .exposeCycle 1, .cycle 3, .insert 2 .negative, .cycle 4, .insert 4 .negative, .cycle 8, .insert
      3 .negative, .cycle 10, .exposeCycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 2, .braid 0 0 0, .cycle 24, .exposeCycle 1, .cycle 3, .cancel 0 0, .insert 4 .positive,
      .cycle 1, .insert 3 .positive, .cycle 25, .exposeCycle 1, .cycle 24, .braid 0 0 0, .cycle 2,
      .braid 0 0 0, .cycle 26, .exposeCycle 1, .cycle 24, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cancel 0 0, .cycle 21, .exposeCycle 1, .cycle 2, .cancel 0 0, .cycle 22,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cancel 0 0, .cycle 6, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 23, .braid 0 0 0, .cycle 24, .exposeCycle 1, .exposeCycle 1, .cycle 21, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 12, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 24, .exposeCycle
      1, .cycle 23, .exposeCycle 1, .cycle 3, .exposeCycle 1, .cycle 22, .braid 0 0 0, .cycle 24,
      .exposeCycle 1, .cycle 4, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert
      2 .positive, .cycle 28, .exposeCycle 1, .exposeCycle 1, .cycle 28, .exposeCycle 1, .cycle 28,
      .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 30, .exposeCycle 1, .cycle
      28, .exposeCycle 1, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle
      27, .exposeCycle 1, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .cycle 28, .exposeCycle 1, .exposeCycle 1, .cycle 23, .cancel 0 0, .cycle
      26, .cancel 0 0, .cycle 22, .braid 0 0 0, .cycle 24, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .cycle 2, .braid 0 0 0, .cycle 24, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 22, .braid 0
      0 0, .cycle 23, .exposeCycle 1, .exposeCycle 1, .cycle 3, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .cycle 22, .braid 0 0 0, .cycle 2, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 27, .exposeCycle 1, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 23, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 5], .trim 28 false, .fixed 4
      [.cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0,
      .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 12, .braid 0 0 0, .cycle 15, .exposeCycle
      1, .cycle 2, .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 13, .cancel 0 0, .cycle 10, .exposeCycle 1, .cycle 9, .braid 0 0 0]]),
   ([p 0, m 1, p 0, p 2, m 1, m 1, p 2, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 7], .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, p 2, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, m 2, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.exposeCycle 8, .cycle 5, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0
      0, .cycle 7, .braid 0 0 0, .cycle 11, .braid 0 0 0], .flype 12 2 3 true, .fixed 5 [.braid 0 0 0,
      .cycle 11, .braid 2 2 2, .cycle 2, .exposeCycle 4, .cycle 2, .braid 0 3 4, .cycle 11, .braid 1 1
      1], .trim 1 false]),
   ([p 0, m 1, p 0, m 2, p 1, p 1, p 2, p 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, p 1, p 1, p 2, p 1, m 3, m 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, p 2, m 1, m 1, p 2, p 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 7], .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, p 2, p 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, m 1, m 1, m 2, p 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 7,
      .braid 0 0 0, .cycle 11, .braid 0 0 0], .flype 12 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11,
      .braid 2 2 2, .cycle 2, .exposeCycle 4, .cycle 2, .braid 0 3 4, .cycle 11, .braid 1 1 1], .trim
      1 false])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay24322_2_checked : checkDetectionReplayTable replay24322_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
