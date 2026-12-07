import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_8 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, m 0, p 2, m 3, m 4, p 3, m 2, p 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, m 4, p 3, m 2, p 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, m 4, p 3, m 2, p 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, m 4, p 3, p 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, m 4, p 3, p 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 2, m 3, m 4, p 3, m 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 1 1 7, .cycle 8, .braid 1 1 2, .cycle 3,
      .braid 1 1 1], .trim 1 false]),
   ([p 0, p 0, m 1, m 0, p 2, m 3, m 4, p 3, m 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, m 3, m 4, p 3, m 2, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 1 1 7, .cycle 8, .braid 1 1 2, .cycle 2,
      .braid 0 1 1, .cycle 2, .cancel 0 1]]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, p 4, m 3, p 2, p 1, p 4, m 3, p 2],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2,
      .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 3, .cycle 5, .braid 0 0 0, .cycle 10,
      .cancel 0 2]]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 4, m 3, m 2, p 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 3, p 4, m 3, m 2, p 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, p 4, m 3, m 2, p 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 4, m 3, p 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, p 4, m 3, p 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, p 4, m 3, m 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, p 4, m 3, m 2, m 1, p 4, m 3, p 2],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 1 1 7], .exchange 1 11 false, .fixed 5
      [.braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, p 1, m 0, p 2, m 3, p 4, m 3, m 2, m 1, p 4, m 3, p 2],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .insert 1 .negative, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 20, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .exposeCycle 1, .cycle 17, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 22, .cancel 0 0, .insert
      1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4
      .negative, .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .cycle 26, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle
      1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 28, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 27, .cancel 0 0, .cycle 30, .cancel 0 0,
      .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 1], .trim 22
      true, .fixed 4 [.insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 0 .positive, .cycle 26, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 27, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .cancel 0 0,
      .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 19, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 19, .cancel 0 0, .cycle 21,
      .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 13, .cancel 0 0, .cycle 15, .cancel 0 0, .cycle 13,
      .cancel 0 0, .cycle 11, .cancel 0 0]]),
   ([p 0, p 0, m 1, p 0, m 2, p 3, m 4, p 3, m 2, p 1, m 4, m 3, p 2],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2,
      .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 3, .cycle 5, .braid 0 0 0, .cycle 10,
      .cancel 0 2]]),
   ([p 0, p 0, m 1, p 0, p 2, m 3, m 4, p 3, m 2, p 1, m 4, m 3, p 2],
    [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 1 1 7, .cycle 8, .braid 1 1 2, .cycle 2,
      .braid 1 5 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, m 4, p 3, m 2, p 1, m 4, m 3, p 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_8_checked : checkDetectionReplayTable replay32332_8 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
