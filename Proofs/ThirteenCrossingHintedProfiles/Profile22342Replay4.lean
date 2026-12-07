import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_4 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 2, m 3, p 2, m 1, m 3, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.cycle 5, .insert 2 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      9, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .insert 1 .negative, .cycle 11, .exposeCycle
      1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cancel 0 0, .cycle 13, .exposeCycle 1, .cycle 12, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .insert 1 .negative, .insert 0 .negative, .cycle 1, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 24, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 23, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .braid 0
      0 0, .cycle 2, .cancel 0 0, .cycle 26, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 28, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 30,
      .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative,
      .cycle 1, .insert 4 .negative, .cycle 32, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 31, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0,
      .cycle 30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 1], .trim 26 true, .fixed 4 [.insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 30, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0
      0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 23, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 17, .cancel 0 0,
      .cycle 19, .cancel 0 0, .cycle 17, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 11, .insert 2
      .positive, .cycle 14, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 1, .exposeCycle 1, .cancel 0
      0]]),
   ([p 0, m 1, p 0, m 3, p 2, p 4, p 3, p 2, m 1, p 2, m 3, m 3, p 4],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 9, .braid 0 0 2],
      .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_4_checked : checkDetectionReplayTable replay22342_4 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
