import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay24322_3 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 1, m 1, p 2, p 4, m 3, p 2, p 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 6, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .exposeCycle 1, .cycle 2, .insert 1 .positive, .cycle 15, .braid 0 0 0, .cycle 3, .cancel 0 0,
      .cycle 2, .exposeCycle 1, .cycle 2, .insert 2 .negative, .cycle 1, .exposeCycle 1, .cycle 2,
      .insert 2 .negative, .cycle 17, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 24,
      .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 32, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 31, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4
      .negative, .cycle 40, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 39, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 41, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 39, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 39, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle
      38, .cancel 0 0, .cycle 36, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 35, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 39,
      .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 40, .exposeCycle 1, .cycle 43, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .braid 0 0 0,
      .cycle 5, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0,
      .cycle 36, .cancel 0 0, .insert 4 .negative, .cycle 30, .braid 0 0 0, .cycle 2, .cancel 0 0,
      .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 31,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 35, .exposeCycle
      1, .cycle 39, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 36, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 5,
      .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32,
      .cancel 0 0, .insert 4 .negative, .cycle 28, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 30, .cancel 0 0,
      .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1,
      .insert 4 .negative, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 29, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 34, .cancel 0 0, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 36, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33,
      .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle
      1, .insert 4 .negative, .cycle 40, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0,
      .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 8], .trim 34 true, .fixed 4 [.insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 38, .cancel 0 0, .cycle 39, .cancel 0 0, .cycle 37, .cancel 0 0, .cycle 35,
      .cancel 0 0, .insert 0 .positive, .cycle 33, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 38,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 40, .exposeCycle 1, .cycle 37,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .cancel 0 0, .cycle 39, .cancel 0 0,
      .cycle 37, .cancel 0 0, .cycle 35, .cancel 0 0, .insert 0 .positive, .cycle 33, .insert 2
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 38, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 40, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 37, .cancel 0 0, .cycle 39, .cancel 0 0, .cycle 37, .cancel 0 0, .cycle
      31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 31, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0
      0, .cycle 25, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0
      0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .cancel
      0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 19, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 13,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 13, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      15, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 13, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 13, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      15, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay24322_3_checked : checkDetectionReplayTable replay24322_3 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
