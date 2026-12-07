import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_2 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, p 0, m 3, p 4, m 3, p 2, p 4, p 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .exposeCycle 5, .cycle 3, .braid 1 1
      1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 4, p 3, m 2, p 3, p 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 4, p 3, m 2, p 3, p 4, m 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
      2, .braid 2 2 2, .cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 3, .cycle 11, .braid 1 1 1],
      .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 3, m 2, p 4, m 3, p 4, p 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 3, m 2, p 4, m 3, p 4, p 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 3, p 2, p 4, m 3, p 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 3, m 2, p 4, m 3, p 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 5], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
      2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 3,
      .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 3, m 2, m 4, p 3, m 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.exposeCycle 4, .cycle 6, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.cycle 8,
      .exposeCycle 5, .cycle 3, .braid 1 1 3, .cycle 8, .braid 0 0 3, .cycle 10, .cancel 0 2]]),
   ([p 0, p 0, m 1, m 0, p 3, m 2, m 4, p 3, m 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 0, m 3, m 2, m 4, p 3, m 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 3, m 2, m 4, p 3, m 4, m 3, p 2, m 1, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 3, p 2, p 4, m 3, p 4, p 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .cycle 6, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.cycle 8,
      .exposeCycle 5, .cycle 3, .braid 1 1 3, .cycle 8, .braid 0 0 3, .cycle 10, .cancel 0 2]]),
   ([p 0, p 0, m 1, m 0, m 3, p 2, p 4, m 3, p 4, p 3, m 2, p 1, m 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 3, m 2, p 4, m 3, p 4, p 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 5], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
      2, .braid 2 2 2, .cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 3, .cycle 11, .braid 1 1 1],
      .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 3, m 2, p 4, m 3, p 4, p 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 5], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
      2, .braid 2 2 2, .cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 3, .cycle 11, .braid 1 1 1],
      .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 3, p 2, p 4, m 3, p 4, m 3, m 2, p 1, m 2],
    [.fixed 5 [.cycle 4, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 11, .insert 2
      .negative, .cycle 3, .exposeCycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle
      3, .exposeCycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 3, .exposeCycle 1,
      .insert 1 .positive, .cycle 25, .braid 0 0 0, .cycle 26, .exposeCycle 1, .cycle 26, .insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle
      32, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4
      .negative, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid
      0 0 0, .cycle 3, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 32, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle
      31, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .braid 0 0 0, .cycle 2, .cancel 0 0,
      .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 33,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 36, .cancel 0 0, .insert 0 .negative,
      .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative,
      .cycle 1, .insert 4 .negative, .cycle 44, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44,
      .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 5], .trim 38 true, .fixed 4
      [.cycle 37, .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 34, .cancel 0 0, .cycle 35, .cancel 0 0, .insert 0 .positive, .cycle
      1, .braid 0 0 0, .cycle 31, .cancel 0 0, .cycle 33, .cancel 0 0, .insert 0 .positive, .cycle 1,
      .braid 0 0 0, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 31, .cancel 0 0,
      .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .insert 0 .positive, .cycle 24, .cancel 0 0,
      .cycle 25, .cancel 0 0, .insert 0 .positive, .cycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0,
      .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .cycle 7, .cancel 0 0, .cycle 1, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, p 3, m 2, m 4, p 3, m 4, m 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 5, .cycle 5, .braid 0 0 0, .cycle 8, .exposeCycle 5,
      .cycle 3, .braid 1 1 2, .cycle 2, .braid 1 2 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 3, m 2, m 4, p 3, m 4, m 3, m 2, p 1, m 2],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 5, .cycle 5, .braid 0 0 0, .cycle 8, .exposeCycle 5,
      .cycle 3, .braid 1 1 2, .cycle 2, .braid 1 2 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 3, m 2, p 3, p 4, m 3, p 2, m 1, p 2, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 3, m 2, p 3, p 4, m 3, m 2, p 1, m 2, p 4],
    [.fixed 5 [.exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .braid 2 2 2,
      .cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 3, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 4, m 3, p 2, p 4, p 3, m 2, m 1, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_2_checked : checkDetectionReplayTable replay32332_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
