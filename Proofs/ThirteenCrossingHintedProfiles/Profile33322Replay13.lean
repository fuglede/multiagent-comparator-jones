import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33322_13 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, m 0, m 2, m 4, p 3, p 2, m 1, m 1, m 4, p 3, m 2],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 2, .braid 0 3 3, .cycle 7, .braid 0 3
      4], .exchange 1 8 false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, m 1, m 0, p 2, m 4, p 3, m 2, m 1, m 1, m 4, p 3, m 2],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, m 2, p 1, p 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 2, m 3, m 2, m 1, m 1, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 0 3 3, .cycle 7, .braid 0 3 4], .exchange 1 8
      false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, m 1, m 4, p 3, p 2, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, m 2, m 1, m 1, m 4, p 3, p 2, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .exposeCycle 1, .cycle 7, .exposeCycle 1, .insert 0 .negative, .cycle 1,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 1, .insert 2 .negative,
      .cycle 1, .insert 0 .positive, .cycle 2, .exposeCycle 1, .cycle 15, .cancel 0 0, .cycle 13,
      .exposeCycle 1, .cycle 11, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .exposeCycle 1,
      .exposeCycle 1, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 1, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 4, .exposeCycle 1, .exposeCycle 1,
      .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 6, .exposeCycle 1,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 9,
      .insert 2 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0, .braid 0 0 0, .cycle 12, .cancel 0
      0, .cycle 1, .insert 2 .negative, .cycle 2, .exposeCycle 1, .cycle 11, .cancel 0 0, .cycle 8]]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, p 1, p 1, m 4, p 3, m 2, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, p 2, m 1, m 1, m 4, p 3, m 2, m 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 0 3 3, .cycle 7, .braid 0 3 4], .exchange 1 8
      false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, m 1, m 1, m 4, p 3, m 2, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 4, p 3, m 2, m 1, m 1, p 2, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, m 4, p 3, m 2, m 1, m 1, p 2, m 4, p 3],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0,
      .cycle 2, .cancel 0 0]]),
   ([p 0, p 0, m 1, m 0, p 2, m 4, p 3, m 2, p 1, p 1, m 2, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 4, p 3, p 2, m 1, m 1, m 2, m 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 2, m 4, p 3, m 2, m 1, m 1, m 2, m 4, p 3],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 6, .exposeCycle 4, .cycle 2, .braid 0 0
      2, .cycle 2, .braid 1 1 3, .cycle 2, .braid 0 1 2, .cycle 3, .braid 0 0 3, .cycle 1, .braid 0 0
      3], .trim 1 false]),
   ([p 0, p 0, m 1, m 0, m 2, p 4, m 3, m 2, p 1, p 1, p 2, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33322_13_checked : checkDetectionReplayTable replay33322_13 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
