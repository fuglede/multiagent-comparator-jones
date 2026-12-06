import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay34222_12 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, m 0, m 2, m 1, m 1, m 1, p 4, m 3, p 2, p 4, m 3],
    [.fixed 5 [.cycle 3, .exposeCycle 1, .cycle 3, .exposeCycle 1, .exposeCycle 1, .cycle 10,
      .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 10,
      .exposeCycle 1, .exposeCycle 1, .cycle 12], .flype 8 2 6 true, .fixed 5 [.cycle 12, .exposeCycle
      1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .cycle
      12], .flype 8 2 5 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle
      5, .insert 0 .positive, .cycle 15, .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 17,
      .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 3, .insert 2 .negative, .cycle 4, .insert 4
      .negative, .cycle 5, .insert 4 .negative, .cycle 15, .insert 4 .positive, .cycle 1, .exposeCycle
      1, .cancel 0 0, .cycle 22, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 2, .braid
      0 0 0, .cycle 26, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 1, .insert 2 .negative,
      .cycle 1, .exposeCycle 1, .cycle 26, .cancel 0 0, .cycle 26, .cancel 0 0, .insert 4 .positive,
      .cycle 25, .braid 0 0 0, .cycle 1, .insert 2 .positive, .cycle 4, .exposeCycle 1, .cycle 25,
      .exposeCycle 1, .braid 0 0 0, .cycle 25, .braid 0 0 0, .cycle 8, .insert 4 .positive, .cycle 1,
      .exposeCycle 1, .cycle 28, .cancel 0 0, .cycle 27, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle
      1, .insert 4 .negative, .cycle 28, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 3, .cancel 0
      0, .cycle 24, .cancel 0 0, .cycle 22, .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 20, .braid 0 0 0, .cycle 2], .trim 20 false, .fixed 4 [.cycle 19, .cancel 0 0, .cycle 2,
      .braid 0 0 0, .cycle 17, .cancel 0 0, .cycle 9, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 11,
      .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, p 1, m 0, p 2, m 1, m 1, m 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1,
      .braid 0 0 0, .cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 6], .trim 1
      true]),
   ([p 0, p 0, p 1, m 0, m 2, m 1, m 1, m 1, m 3, p 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 3, .exposeCycle 1, .cycle 3, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle
      11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12], .flype 9 2 5 true, .fixed 5 [.cycle
      12, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 9, .exposeCycle 1, .exposeCycle 1,
      .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .cycle 12], .flype 8 2 5
      true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 5, .insert 0
      .positive, .cycle 15, .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 17, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 3, .insert 2 .negative, .cycle 4, .insert 4 .negative, .cycle 5,
      .insert 4 .negative, .cycle 15, .insert 4 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0,
      .cycle 22, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 2, .braid 0 0 0, .cycle
      26, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 1, .insert 2 .negative, .cycle 1,
      .exposeCycle 1, .cycle 26, .cancel 0 0, .cycle 26, .cancel 0 0, .insert 4 .positive, .cycle 25,
      .braid 0 0 0, .cycle 1, .insert 2 .positive, .cycle 4, .exposeCycle 1, .cycle 25, .exposeCycle
      1, .braid 0 0 0, .cycle 25, .braid 0 0 0, .cycle 8, .insert 4 .positive, .cycle 1, .exposeCycle
      1, .cycle 28, .cancel 0 0, .cycle 27, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 1, .insert 4
      .negative, .cycle 28, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 3, .cancel 0 0, .cycle 24,
      .cancel 0 0, .cycle 22, .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle
      20, .braid 0 0 0, .cycle 2], .trim 20 false, .fixed 4 [.cycle 19, .cancel 0 0, .cycle 2, .braid
      0 0 0, .cycle 17, .cancel 0 0, .cycle 9, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 11,
      .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, p 1, m 0, p 2, m 1, m 1, m 1, m 3, m 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1,
      .braid 0 0 0, .cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 6], .trim 1
      true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 1, m 1, m 4, p 3, p 2, p 1, m 4, p 3, p 2],
    [.fixed 5 [.exposeCycle 6, .exposeCycle 6, .cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0],
      .flype 9 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 1, m 1, p 3, p 2, p 1, m 4, p 3, p 2, m 4],
    [.fixed 5 [.exposeCycle 6, .cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0], .flype 9 2 3 true,
      .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1
      true]),
   ([p 0, p 0, m 1, p 0, m 1, m 1, p 2, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0], .flype 9 2 3 true, .fixed 5 [.cycle
      2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 1, m 1, p 2, p 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0], .flype 9 2 3 true, .fixed 5 [.cycle
      2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay34222_12_checked : checkDetectionReplayTable replay34222_12 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
