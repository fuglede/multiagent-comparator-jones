import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_10 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, m 0, p 2, m 3, p 4, m 3, m 2, m 1, p 4, p 3, m 2],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .cycle 1, .insert 3 .negative, .cycle 11, .insert 3 .negative, .cycle 1,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cancel 0 0, .cycle 14,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .insert 1 .negative, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 22, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 19, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 24, .cancel 0 0, .insert 1 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative,
      .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .braid 0 0 0, .cycle 2, .cancel 0 0,
      .cycle 28, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3
      .negative, .cycle 1, .insert 4 .negative, .cycle 30, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .cycle 29, .cancel 0 0, .cycle 32, .cancel 0 0, .cycle 30,
      .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 1], .trim 24 true, .fixed 4
      [.insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 27, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27,
      .cancel 0 0, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 21,
      .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 17,
      .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, p 2, m 3, m 4, p 3, m 2, p 1, m 4, p 3, m 2],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 1 1 7, .cycle 8, .braid 1 1 2, .cycle 3,
      .braid 1 1 1], .trim 1 false]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, m 4, p 3, m 2, p 1, m 4, p 3, m 2],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 1 1 7, .cycle 8, .braid 1 1 2, .cycle 2,
      .braid 0 1 1, .cycle 2, .cancel 0 1]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_10_checked : checkDetectionReplayTable replay32332_10 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
