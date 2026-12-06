import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay34222_9 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, m 1, m 1, m 0, p 2, p 1, p 4, m 3, m 2, p 4, m 3],
    [.flype 0 2 5 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 5,
      .insert 0 .positive, .cycle 15, .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 17, .braid 0
      0 0, .cycle 3, .cancel 0 0, .cycle 3, .insert 2 .negative, .cycle 4, .insert 4 .negative, .cycle
      5, .insert 4 .negative, .cycle 15, .insert 4 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0,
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
   ([p 0, p 0, m 1, m 1, m 1, m 0, m 2, p 1, m 3, p 2, p 4, m 3, p 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .exposeCycle 3, .cycle 1, .braid 0 0 4,
      .cycle 2, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 10, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 1, m 0, p 2, p 1, m 3, m 2, p 4, m 3, p 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 5,
      .insert 0 .positive, .cycle 15, .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 17, .braid 0
      0 0, .cycle 3, .cancel 0 0, .cycle 4, .exposeCycle 1, .cycle 2, .insert 2 .positive, .cycle 17,
      .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 15, .insert 3 .positive, .cycle 19, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 3, .insert 3 .positive, .cycle 19, .braid 0 0 0, .insert 4
      .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 25, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .cycle 30, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 29, .cancel 0 0, .insert 2
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 37, .exposeCycle 1, .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31,
      .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30,
      .cancel 0 0, .cycle 8], .trim 28 false, .fixed 4 [.insert 0 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 28, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle
      1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0,
      .insert 3 .negative, .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 28,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 26, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23,
      .cancel 0 0, .insert 3 .negative, .cycle 20, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0, .cycle 21, .cancel 0 0,
      .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 8, .braid 0 0 0, .cycle 14, .cancel 0 0,
      .cycle 11, .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, m 1, m 1, m 1, m 0, p 2, m 1, p 3, p 2, m 4, p 3, m 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, m 1, m 0, m 2, p 1, m 0, p 1, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 11, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 6, .insert 4
      .positive, .cycle 15, .braid 0 0 0, .cycle 12, .exposeCycle 1, .cycle 3, .cancel 0 0, .cycle 14,
      .insert 4 .positive, .cycle 15, .braid 0 0 0, .insert 4 .positive, .cycle 1, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 21, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .cancel 0 0,
      .cycle 24, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle 28, .cancel 0 0,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 30, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle
      28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 1], .trim 24 false, .fixed 4 [.insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 27, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 29,
      .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .cycle 24, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 22,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel
      0 0, .cycle 15, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel
      0 0]]),
   ([p 0, m 1, m 0, p 2, p 1, m 0, p 1, p 1, m 4, p 3, m 2, m 4, p 3],
    [.fixed 5 [.cycle 2, .exposeCycle 1, .cycle 9, .exposeCycle 1, .exposeCycle 1, .cycle 10,
      .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11,
      .exposeCycle 1, .cycle 9, .insert 1 .positive, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0,
      .cycle 14, .cancel 0 0], .flype 12 2 10 true, .fixed 5 [.cycle 12, .insert 0 .negative, .cycle
      13, .braid 0 0 0, .cycle 5, .insert 0 .negative, .cycle 15, .braid 0 0 0, .cycle 3, .cancel 0 0,
      .cycle 14, .cancel 0 0, .cycle 10, .cancel 0 0, .cycle 9]]),
   ([p 0, p 1, m 0, m 2, p 1, m 0, p 1, p 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.braid 0 0 0], .exchange 1 5 true, .fixed 5 [.braid 0 0 0, .cycle 4, .braid 0 0 0,
      .cycle 11, .cancel 0 1]]),
   ([p 0, p 1, m 0, m 2, p 1, m 0, p 1, p 1, m 3, m 2, p 4, m 3, p 4],
    [.fixed 5 [.braid 0 0 0], .exchange 1 5 true, .fixed 5 [.braid 0 0 0, .cycle 4, .braid 0 0 0,
      .cycle 11, .cancel 0 1]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay34222_9_checked : checkDetectionReplayTable replay34222_9 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
