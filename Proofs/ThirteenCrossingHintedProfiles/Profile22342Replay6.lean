import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_6 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, p 2, m 3, p 2, m 1, p 4, p 3, m 2, p 3, m 4, p 3],
    [.fixed 5 [.cycle 9, .insert 4 .negative, .cycle 1, .exposeCycle 1, .cycle 2, .insert 4
      .negative, .cycle 1, .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 2,
      .insert 3 .negative, .cycle 1, .cancel 0 0, .insert 4 .positive, .cycle 1, .insert 3 .positive,
      .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive,
      .cycle 20, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle
      1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25,
      .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 24,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 29, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 31, .exposeCycle 1,
      .cycle 28, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28,
      .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 20, .braid 0 0 0, .cycle 2],
      .trim 22 false, .fixed 4 [.cycle 21, .cancel 0 0, .insert 0 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 24, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 26,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 24, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21,
      .cancel 0 0, .insert 3 .negative, .cycle 18, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 15, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 17, .exposeCycle 1,
      .cycle 20, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 18,
      .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 17, .cancel
      0 0, .cycle 15, .cancel 0 0, .insert 3 .negative, .cycle 12, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 13,
      .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 11, .cancel 0 0, .cycle 9, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, m 3, p 2, m 1, p 4, p 3, m 2, p 3, m 4, p 3],
    [.fixed 5 [.cycle 2, .braid 1 1 1], .exchange 5 9 false, .fixed 5 [.cycle 2, .braid 0 2 2, .cycle
      6, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0, m 1, p 0, p 2, p 3, m 2, m 1, p 4, p 3, m 2, p 3, m 4, p 3],
    [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 10, .cancel 0 2]]),
   ([p 0, m 1, p 0, p 2, p 3, p 2, m 1, m 4, p 3, m 2, p 3, p 4, m 3],
    [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 10, .cancel 0 2]]),
   ([p 0, m 1, p 0, m 2, p 3, p 2, m 1, m 4, p 3, m 2, p 3, p 4, m 3],
    [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 10, .cancel 0 2]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_6_checked : checkDetectionReplayTable replay22342_6 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
