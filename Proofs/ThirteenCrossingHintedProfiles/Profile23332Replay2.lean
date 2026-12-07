import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay23332_2 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, p 1, m 3, m 2, p 1, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.cycle 3, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 6, .insert 2 .positive,
      .cycle 15, .braid 0 0 0, .cycle 16, .cancel 0 0, .cycle 13], .flype 13 2 3 true, .fixed 5
      [.cycle 2, .insert 0 .positive, .cycle 15, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 1,
      .insert 3 .negative, .cycle 12, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .cancel 0 0, .cycle 3, .braid 0 0 0, .cycle 14, .exposeCycle 1, .cycle 12, .braid 0 0 0, .cycle
      9, .exposeCycle 1, .cycle 4, .insert 2 .negative, .cycle 1, .exposeCycle 1, .cancel 0 0, .insert
      0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 20, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1,
      .insert 4 .negative, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28, .cancel 0 0, .insert
      2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 28,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 30,
      .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 28,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle
      28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .insert 4 .negative, .cycle 20,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle
      19, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .cancel 0 0,
      .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 25, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 30,
      .cancel 0 0, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 28, .cancel 0 0, .cycle
      30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle
      10], .trim 22 true, .fixed 4 [.cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel
      0 0, .cycle 15, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 18, .cancel 0 0, .cycle 19, .cancel 0
      0, .cycle 17, .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 1, .braid
      0 0 0, .cycle 16, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 22, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 24, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .cancel 0 0,
      .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .insert 3 .positive,
      .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 21, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 15, .cancel 0 0,
      .cycle 17, .cancel 0 0, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 13, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 13, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 13,
      .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay23332_2_checked : checkDetectionReplayTable replay23332_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
