import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay23332_16 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, p 4, m 3, p 4, m 3, p 2],
    [.fixed 5 [.cycle 5, .insert 1 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      2, .insert 3 .negative, .cycle 4, .insert 4 .negative, .cycle 14, .braid 0 0 0, .cycle 2,
      .cancel 0 0], .flype 0 2 13 false, .fixed 5 [.insert 4 .negative, .cycle 1, .cancel 0 0, .cycle
      12, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 12, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0,
      .cycle 12, .exposeCycle 1, .cycle 3, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle
      15, .exposeCycle 1, .cycle 14, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 16, .exposeCycle 1,
      .cycle 14, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 16, .exposeCycle 1, .cycle 3, .cancel 0
      0, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 17, .exposeCycle 1, .cycle 16,
      .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 18, .exposeCycle 1, .cycle 16, .braid 0 0 0, .cycle
      4, .braid 0 0 0, .cycle 18, .exposeCycle 1, .cycle 2, .exposeCycle 1, .cycle 16, .braid 0 0 0,
      .cycle 2, .insert 2 .positive, .cycle 20, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 17,
      .braid 0 0 0, .cycle 4], .trim 20 false, .fixed 4 [.cycle 19, .cancel 0 0, .cycle 17, .cancel 0
      0, .cycle 15, .cancel 0 0, .cycle 11, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0
      0, .cycle 10]]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 4, m 3, p 4, m 3, p 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, p 4, m 3, p 4, p 3, m 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0], .flype 12 2 3
      false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 4, m 3, p 4, p 3, m 2],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, m 4, p 3, p 2, m 4, p 3, m 2, p 3],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, m 4, p 3, m 2, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 4, p 3, m 2, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, m 2, p 3, p 4, m 3, p 2, p 4, p 3],
    [.fixed 5 [.cycle 7, .braid 0 0 0, .cycle 6, .exposeCycle 7, .cycle 6, .braid 0 0 1], .flype 3 2
      3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 1, m 2, p 1, m 2, p 3, p 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 6, .braid 0 0 0, .cycle 4, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid
      0 0 0, .cycle 12, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay23332_16_checked : checkDetectionReplayTable replay23332_16 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
