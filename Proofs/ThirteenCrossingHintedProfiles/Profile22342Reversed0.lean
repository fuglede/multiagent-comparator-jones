import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def reversed22342_0 : ShorteningTable 5 :=
  [([p 3, p 4, m 2, m 3, p 4, m 2, m 3, m 3, m 1, p 2, p 0, m 1, p 0],
    [.fixed 5 [.cycle 1, .exposeCycle 1, .cycle 2, .insert 4 .negative, .cycle 13, .insert 3
      .negative, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0], .flype 0 2 13 false, .fixed 5
      [.insert 4 .negative, .cycle 1, .cancel 0 0, .cycle 5, .insert 1 .positive, .cycle 15, .braid 0
      0 0, .cycle 13, .exposeCycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 6,
      .braid 0 0 0, .cycle 20, .exposeCycle 1, .cycle 3, .insert 3 .positive, .cycle 1, .insert 2
      .positive, .cycle 23, .exposeCycle 1, .cycle 22, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle
      24, .exposeCycle 1, .cycle 22, .braid 0 0 0, .braid 0 0 0, .cycle 24, .exposeCycle 1, .cycle 3,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 27, .exposeCycle 1, .cycle 26, .braid
      0 0 0, .cycle 2, .braid 0 0 0, .cycle 28, .exposeCycle 1, .cycle 26, .braid 0 0 0, .cycle 28,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 26, .braid 0 0 0, .cycle 28, .exposeCycle
      1, .cycle 27, .exposeCycle 1, .cycle 4, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 31, .exposeCycle 1, .cycle 30, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 32,
      .exposeCycle 1, .cycle 30, .exposeCycle 1, .exposeCycle 1, .cycle 30, .braid 0 0 0, .insert 4
      .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 38, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle
      38, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0
      0 0, .cycle 37, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 47, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 49, .exposeCycle 1,
      .cycle 46, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 49,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 42, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 47, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 45, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .insert 0 .positive,
      .cycle 1, .braid 0 0 0, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 41, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41,
      .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38,
      .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 42, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 43, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 41, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41,
      .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 33,
      .cancel 0 0, .cycle 36, .cancel 0 0, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle
      1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 41,
      .exposeCycle 1, .cycle 38, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 37, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0,
      .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 2,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 36,
      .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 2 .positive, .cycle 1,
      .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 39, .exposeCycle 1, .braid 0 0 0, .cycle 36, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 39, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 37,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .cancel 0 0,
      .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0,
      .braid 0 0 0, .cycle 2], .trim 32 false, .fixed 4 [.cycle 31, .cancel 0 0, .insert 0 .negative,
      .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative,
      .cycle 34, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 35, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 36, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 42, .exposeCycle
      1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 40, .exposeCycle 1, .braid 0 0 0,
      .cycle 4, .cancel 0 0, .cycle 41, .cancel 0 0, .cycle 39, .cancel 0 0, .cycle 33, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 35, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 32, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 34,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 35, .cancel 0 0, .insert 3
      .negative, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid
      0 0 0, .cycle 3, .cancel 0 0, .cycle 33, .cancel 0 0, .insert 3 .negative, .cycle 30,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 29, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0
      0, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 3 .negative, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 30, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 31, .cancel 0 0, .insert 3 .negative, .cycle 24,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 30,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25,
      .cancel 0 0, .insert 3 .negative, .cycle 22, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .cycle 23, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle
      1, .insert 3 .negative, .cycle 24, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0,
      .cycle 21, .cancel 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7, .cancel 0 0,
      .cycle 15, .cancel 0 0, .cycle 13, .exposeCycle 1, .cycle 3, .braid 0 0 0, .cycle 2, .cancel 0
      0, .cycle 10]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem reversed22342_0_checked : checkDetectionReplayTable reversed22342_0 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
