import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33322_4 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, m 1, p 0, m 3, m 2, p 4, m 3, p 2, m 1, p 2, p 4],
    [.fixed 5 [.cycle 6, .exposeCycle 1, .cycle 2, .insert 2 .positive, .cycle 13, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 3,
      .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .insert 3
      .negative, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 20, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 22, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle
      1, .cycle 31, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 24, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 28,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 36, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 39,
      .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      32, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 37, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 35, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0
      0, .cycle 32, .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert
      2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 36,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 35, .cancel 0 0, .cycle 38,
      .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 27, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 30, .cancel 0 0,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 35, .exposeCycle 1, .cycle 32, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 29, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel
      0 0, .cycle 30, .cancel 0 0, .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23,
      .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 28, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 25, .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle
      1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 4,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 36, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 4, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 35,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 32, .cancel 0 0, .cycle 38,
      .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 3,
      .braid 0 0 0, .cycle 30, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 3, .exposeCycle 1,
      .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 30, .exposeCycle 1, .cycle 2, .exposeCycle 1,
      .cycle 28, .braid 0 0 0, .cycle 28, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 4,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 28, .braid 0 0 0,
      .cycle 2, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 34, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 3, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 35,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 35, .exposeCycle 1, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 6],
      .trim 36 false, .fixed 4 [.cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0
      0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0
      0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle
      25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .cancel 0 0, .insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 25, .cancel 0 0,
      .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle
      31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle
      31, .cancel 0 0, .cycle 29, .cancel 0 0, .insert 3 .negative, .cycle 26, .cancel 0 0, .cycle 27,
      .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 0 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 26,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 25, .exposeCycle 1, .cycle 28, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 27,
      .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 3 .negative, .cycle 20,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .cycle 22, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 20, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle
      19, .cancel 0 0, .cycle 17, .cancel 0 0, .insert 3 .negative, .cycle 14, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 13, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 13, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 13, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 15, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel
      0 0, .cycle 11, .cancel 0 0]]),
   ([p 0, p 0, m 1, m 1, m 0, p 3, p 2, m 4, p 3, m 2, p 1, m 2, m 4],
    [.fixed 5 [.exposeCycle 5, .exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle
      6, .braid 0 0 3, .cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .exposeCycle 2,
      .braid 1 1 3], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, p 4, m 3, p 2, p 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 5, .exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle
      2, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, m 3, p 2, p 2, m 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .exposeCycle
      2, .cycle 1, .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, m 2, m 4, p 3, m 2, p 1, m 4, p 3, p 2],
    [.fixed 5 [.exposeCycle 6], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .exposeCycle
      2, .exposeCycle 2, .exposeCycle 3, .exposeCycle 3, .cycle 1, .braid 0 0 2, .cycle 2, .braid 0 0
      1, .cycle 1, .braid 0 0 1, .cycle 2, .cancel 0 1]]),
   ([p 0, p 0, m 1, m 1, m 0, m 2, m 4, p 3, p 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0
      5], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, p 0, p 2, p 4, m 3, m 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 0 2 2, .cycle 6, .braid 0 4
      5], .exchange 1 9 false, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, p 4, m 3, m 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0
      5], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, m 2, m 4, p 3, p 2, p 1, m 4, p 3, m 2],
    [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 0 2 2, .cycle 6, .braid 0 4
      5], .exchange 1 9 false, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, m 4, p 3, p 2, m 1, m 4, p 3, m 2],
    [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0
      5], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 4, p 3, m 2, m 1, m 4, p 3, m 2],
    [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0
      5], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, p 0, p 2, m 3, m 2, m 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 4, .braid 1 1 1, .cycle 2, .braid 0 2 2, .cycle 6, .braid 0 4 5], .exchange 1 9
      false, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, m 3, m 2, m 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0 5], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, m 2, p 3, m 2, p 1, m 4, p 3, p 2, m 4],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2,
      .exposeCycle 3, .exposeCycle 3, .cycle 1, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 1, .braid
      0 0 1, .cycle 2, .cancel 0 1]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33322_4_checked : checkDetectionReplayTable replay33322_4 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
