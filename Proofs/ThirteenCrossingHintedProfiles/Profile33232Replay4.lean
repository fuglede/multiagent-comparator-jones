import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33232_4 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, p 1, m 0, p 2, p 1, m 3, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 9, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      2, .exposeCycle 1, .cycle 4, .exposeCycle 1, .cycle 6, .exposeCycle 1, .cycle 11, .exposeCycle
      1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12,
      .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 9, .insert 0
      .negative, .cycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 0 .positive, .cycle 2, .exposeCycle 1, .cycle 15, .cancel
      0 0, .cycle 13, .exposeCycle 1, .cycle 11, .exposeCycle 1, .braid 0 0 0, .cycle 13, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .braid 0 0 0, .cycle 11, .insert 2 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0, .braid 0 0
      0, .cycle 14, .cancel 0 0, .cycle 1, .insert 2 .negative, .cycle 2, .exposeCycle 1, .cycle 13,
      .cancel 0 0, .cycle 1], .trim 12 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, m 1, m 3, p 4, m 3, p 2, m 3, p 4],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, p 1, p 3, m 4, m 3, p 2, m 3, m 4],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .braid 3 3 3, .cycle 4, .braid 0 0 3,
      .cycle 2, .braid 0 0 2, .cycle 1, .braid 0 0 2, .cycle 2, .braid 0 0 1], .flype 3 2 3 false,
      .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 1, p 3, m 4, m 3, p 2, m 3, m 4],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, p 1, m 4, m 3, p 2, m 3, m 4, p 3],
    [.fixed 5 [.exposeCycle 7], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .exposeCycle
      3, .cycle 1, .braid 0 0 5, .cycle 2, .braid 0 0 4, .cycle 1, .braid 0 0 4, .cycle 11,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 7], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 1, m 4, m 3, p 2, m 3, m 4, p 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, m 1, p 4, m 3, p 2, m 3, p 4, m 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 1, p 3, p 2, p 4, m 3, p 4, p 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 1, m 3, p 2, p 4, m 3, p 4, p 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, p 0, m 2, m 1, m 3, p 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 12, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      8, .exposeCycle 1, .insert 3 .positive, .cycle 13, .braid 0 0 0, .insert 4 .positive, .cycle 1,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 20, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .cycle 24, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .cancel 0 0, .cycle 30,
      .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 8],
      .trim 22 false, .fixed 4 [.insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert
      2 .negative, .cycle 1, .insert 3 .negative, .cycle 22, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 28, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle
      27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 3 .negative, .cycle 20,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 15, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 22, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 20, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0,
      .insert 3 .negative, .cycle 14, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 15, .cancel
      0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0]]),
   ([p 0, p 0, m 1, m 1, p 0, p 2, m 1, m 3, m 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 12, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      8, .exposeCycle 1, .insert 3 .positive, .cycle 13, .braid 0 0 0, .insert 4 .positive, .cycle 1,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 20, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 27, .exposeCycle 1,
      .cycle 24, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .cancel 0 0, .cycle 30,
      .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 8],
      .trim 22 false, .fixed 4 [.insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert
      2 .negative, .cycle 1, .insert 3 .negative, .cycle 22, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 28, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle
      27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 3 .negative, .cycle 20,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 15, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 22, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 20, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0,
      .insert 3 .negative, .cycle 14, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 15, .cancel
      0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0]]),
   ([p 0, p 0, m 1, m 1, m 0, m 2, m 1, m 3, p 2, m 4, p 3, m 4, p 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33232_4_checked : checkDetectionReplayTable replay33232_4 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
