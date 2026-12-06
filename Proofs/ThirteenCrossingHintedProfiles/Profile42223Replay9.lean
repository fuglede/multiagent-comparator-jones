import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay42223_9 : ShorteningTable 5 :=
  [([p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 4, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 7], .flype 0 2 4 false, .fixed 5 [.cycle 3, .insert 3 .positive, .cycle 13,
      .braid 0 0 0, .cycle 7, .insert 4 .positive, .cycle 15, .braid 0 0 0, .cycle 11, .exposeCycle 1,
      .cycle 6, .insert 4 .positive, .cycle 17, .braid 0 0 0, .cycle 18, .cancel 0 0, .cycle 16,
      .insert 4 .positive, .cycle 17, .braid 0 0 0, .insert 4 .positive, .cycle 1, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      25, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .cancel 0 0, .cycle
      26, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .cancel 0 0, .cycle 30,
      .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 35, .exposeCycle 1, .cycle 32,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 31, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 36, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 35, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle
      34, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 1], .trim 30 false, .fixed 4 [.insert 0
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 36, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 34, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 35, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 23, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 30, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 21, .exposeCycle 1, .cycle 24, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 23,
      .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15,
      .cancel 0 0, .cycle 13, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay42223_9_checked : checkDetectionReplayTable replay42223_9 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
