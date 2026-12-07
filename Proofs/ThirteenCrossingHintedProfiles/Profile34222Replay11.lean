import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay34222_11 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, m 0, p 2, m 1, m 4, p 3, m 2, m 1, m 1, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 1, p 4, m 3, m 2, p 1, p 1, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 0 2 2, .cycle 2, .cancel 0 2]]),
   ([p 0, p 0, p 1, m 0, p 2, p 1, p 4, m 3, p 2, m 1, m 1, p 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0, p 0, p 1, p 0, m 2, p 1, p 4, m 3, p 2, m 1, m 1, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 0 2 2, .cycle 2, .cancel 0 2]]),
   ([p 0, p 0, p 1, p 0, p 2, p 1, p 4, m 3, m 2, m 1, m 1, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 0 2 2, .cycle 2, .cancel 0 2]]),
   ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, p 1, p 1, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 0 3 3, .cycle 2, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, p 2, p 1, m 3, p 2, m 1, m 1, p 4, m 3, p 4],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 1, m 1, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 0 3 3, .cycle 2, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 0, p 2, p 1, m 3, m 2, m 1, m 1, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 0 3 3, .cycle 2, .cancel 0 3]]),
   ([p 0, p 0, m 1, p 0, p 2, p 1, p 3, p 2, m 1, m 1, m 4, p 3, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 0,
      .cycle 1, .braid 0 0 0, .cycle 8, .braid 0 0 2, .cycle 1, .braid 0 0 2, .cycle 4, .braid 0 0 4,
      .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, m 1, m 1, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 1, m 1, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 1, m 4, p 3, m 2, m 1, m 4, p 3, p 2, p 1],
    [.flype 0 2 3 true, .fixed 5 [.cycle 12, .braid 0 0 0], .flype 2 3 11 true, .fixed 5 [.cycle 11,
      .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, m 4, p 3, p 2, m 1, m 4, p 3, m 2, p 1],
    [.flype 0 2 3 true, .fixed 5 [.cycle 12, .braid 0 0 0], .flype 2 3 11 true, .fixed 5 [.cycle 11,
      .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 4, m 3, m 2, p 1, p 4, m 3, m 2, p 1],
    [.flype 0 2 3 true, .fixed 5 [.cycle 12, .braid 0 0 0], .flype 2 3 11 true, .fixed 5 [.cycle 11,
      .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, m 4, p 3, p 2, p 1, m 4, p 3, p 2, m 1],
    [.fixed 5 [.exposeCycle 5, .exposeCycle 5, .exposeCycle 7, .cycle 4, .braid 0 0 0, .cycle 2,
      .braid 0 0 0], .flype 7 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 3, .cycle 2,
      .braid 0 0 1, .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0 5, .cycle 11, .braid 1 1 1], .trim 1
      true]),
   ([p 0, p 0, p 1, m 0, p 1, p 4, m 3, m 2, m 1, p 4, m 3, p 2, m 1],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 0, p 1, p 4, m 3, p 2, m 1, p 4, m 3, m 2, m 1],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, m 3, m 2, p 1, p 4, m 3, m 2, p 1, p 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 11, .braid 0 1 1, .exposeCycle 3], .flype 2 3 11 true,
      .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 0, p 1, m 3, m 2, m 1, p 4, m 3, p 2, m 1, p 4],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, p 1, m 0, p 1, m 3, p 2, m 1, p 4, m 3, m 2, m 1, p 4],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, m 1, p 0, m 1, p 3, m 2, m 1, m 4, p 3, p 2, p 1, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 11, .braid 0 1 1, .exposeCycle 3], .flype 2 3 11 true,
      .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 3, p 2, m 1, m 4, p 3, m 2, p 1, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 11, .braid 0 1 1, .exposeCycle 3], .flype 2 3 11 true,
      .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 3, p 2, p 1, m 4, p 3, p 2, m 1, m 4],
    [.fixed 5 [.exposeCycle 5, .exposeCycle 7, .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0],
      .flype 7 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 1,
      .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0 5, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 1, m 2, m 1, m 4, p 3, p 2, p 1, m 4, p 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 10, .braid 0 2 2, .exposeCycle 3, .exposeCycle 3], .flype 2
      3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 2, m 1, m 4, p 3, m 2, p 1, m 4, p 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 10, .braid 0 2 2, .exposeCycle 3, .exposeCycle 3], .flype 2
      3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 4, p 3, p 2, m 1, m 4, p 3],
    [.fixed 5 [.exposeCycle 7, .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0], .flype 7 2 3 true,
      .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 1, .cycle 9, .braid 0 0
      2, .cycle 4, .braid 0 0 5, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, p 4, m 3, m 2, p 1, p 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 10, .braid 0 2 2, .exposeCycle 3, .exposeCycle 3], .flype 2
      3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, p 4, m 3, p 2, m 1, p 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, p 4, m 3, m 2, m 1, p 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0, p 0, m 1, p 0, m 1, m 2, p 1, m 3, m 2, p 1, p 4, m 3, p 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 9, .braid 0 3 3, .exposeCycle 3, .exposeCycle 3,
      .exposeCycle 3], .flype 2 3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, p 2, m 1, p 4, m 3, p 4],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, p 1, p 2, m 1, m 3, m 2, m 1, p 4, m 3, p 4],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, p 1, m 4, p 3, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 9, .braid 0 3 3, .exposeCycle 3, .exposeCycle 3,
      .exposeCycle 3], .flype 2 3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 1, m 4, p 3, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 9, .braid 0 3 3, .exposeCycle 3, .exposeCycle 3,
      .exposeCycle 3], .flype 2 3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 1, m 4, p 3, m 4],
    [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0], .flype 7 2 3 true, .fixed 5 [.cycle
      2, .exposeCycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 1, .cycle 9, .braid 0 0 2, .cycle 4,
      .braid 0 0 5, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 4, p 3, p 2, m 1, m 1, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 4, m 3, m 2, m 1, m 1, m 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 3, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 3, .exposeCycle 1,
      .exposeCycle 1, .cycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 7, .exposeCycle 1, .exposeCycle
      1, .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle
      2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 15,
      .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 17, .braid 0 0 0, .cycle 3, .cancel 0 0,
      .cycle 3, .insert 2 .negative, .cycle 4, .insert 4 .negative, .cycle 5, .insert 4 .negative,
      .cycle 15, .insert 4 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0, .cycle 22, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 2, .braid 0 0 0, .cycle 26, .exposeCycle 1,
      .cycle 2, .exposeCycle 1, .cycle 1, .insert 2 .negative, .cycle 1, .exposeCycle 1, .cycle 26,
      .cancel 0 0, .cycle 26, .cancel 0 0, .insert 4 .positive, .cycle 25, .braid 0 0 0, .cycle 1,
      .insert 2 .positive, .cycle 4, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle
      25, .braid 0 0 0, .cycle 8, .insert 4 .positive, .cycle 1, .exposeCycle 1, .cycle 28, .cancel 0
      0, .cycle 27, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 1, .insert 4 .negative, .cycle 28,
      .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 3, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle
      22, .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 20, .braid 0 0 0, .cycle 2],
      .trim 20 false, .fixed 4 [.cycle 19, .cancel 0 0, .cycle 2, .braid 0 0 0, .cycle 17, .cancel 0
      0, .cycle 9, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 11, .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, p 1, m 0, p 4, m 3, p 2, m 1, m 1, m 1, p 4, m 3, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle
      1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 3, m 2, m 1, m 1, m 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 3, .exposeCycle 1, .exposeCycle 1, .cycle 3, .exposeCycle 1, .exposeCycle 1,
      .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 10,
      .exposeCycle 1, .exposeCycle 1, .cycle 12], .flype 7 2 7 true, .fixed 5 [.cycle 12, .exposeCycle
      1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .cycle 12], .flype 8 2 5 true, .fixed 5 [.cycle 2,
      .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 5, .insert 0 .positive, .cycle 15, .braid 0
      0 0, .cycle 5, .insert 0 .positive, .cycle 17, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 3,
      .insert 2 .negative, .cycle 4, .insert 4 .negative, .cycle 5, .insert 4 .negative, .cycle 15,
      .insert 4 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0, .cycle 22, .insert 3 .negative,
      .cycle 1, .insert 4 .negative, .cycle 2, .braid 0 0 0, .cycle 26, .exposeCycle 1, .cycle 2,
      .exposeCycle 1, .cycle 1, .insert 2 .negative, .cycle 1, .exposeCycle 1, .cycle 26, .cancel 0 0,
      .cycle 26, .cancel 0 0, .insert 4 .positive, .cycle 25, .braid 0 0 0, .cycle 1, .insert 2
      .positive, .cycle 4, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 25, .braid
      0 0 0, .cycle 8, .insert 4 .positive, .cycle 1, .exposeCycle 1, .cycle 28, .cancel 0 0, .cycle
      27, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 1, .insert 4 .negative, .cycle 28, .exposeCycle
      1, .cycle 27, .cancel 0 0, .cycle 3, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 22, .cancel 0
      0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 20, .braid 0 0 0, .cycle 2], .trim 20 false,
      .fixed 4 [.cycle 19, .cancel 0 0, .cycle 2, .braid 0 0 0, .cycle 17, .cancel 0 0, .cycle 9,
      .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 11, .cancel 0 0, .cycle 10]]),
   ([p 0, p 0, p 1, m 0, m 3, p 2, m 1, m 1, m 1, p 4, m 3, m 2, p 4],
    [.fixed 5 [.exposeCycle 4, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0
      0, .cycle 1, .braid 0 0 0, .cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 3, p 2, m 1, m 1, m 1, m 4, p 3, p 2, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay34222_11_checked : checkDetectionReplayTable replay34222_11 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
