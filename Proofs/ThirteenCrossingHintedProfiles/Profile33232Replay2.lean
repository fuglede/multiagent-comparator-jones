import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33232_2 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, p 1, m 0, m 4, m 3, p 2, p 1, m 3, m 4, p 3, m 2],
    [.fixed 5 [.cycle 11, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0,
      .exposeCycle 1, .cycle 4, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 4, .exposeCycle
      1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12, .insert 0 .positive, .cycle
      13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .cycle 10,
      .exposeCycle 1, .exposeCycle 1, .cycle 10, .exposeCycle 1, .exposeCycle 1, .cycle 3, .insert 0
      .negative, .cycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 1,
      .insert 2 .negative, .cycle 1, .insert 0 .positive, .cycle 2, .exposeCycle 1, .cycle 15, .cancel
      0 0, .cycle 13, .exposeCycle 1, .cycle 11, .exposeCycle 1, .braid 0 0 0, .cycle 13, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .braid 0 0 0, .cycle 11, .insert 2 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0, .braid 0 0
      0, .cycle 14, .cancel 0 0, .cycle 1, .insert 2 .negative, .cycle 2, .exposeCycle 1, .cycle 13,
      .cancel 0 0, .cycle 1], .trim 12 true]),
   ([p 0, p 0, p 1, p 1, m 0, p 4, m 3, p 2, m 1, m 3, p 4, m 3, m 2],
    [.fixed 5 [.exposeCycle 5, .exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle
      2, .cycle 1, .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 3, m 2, m 1, p 4, m 3, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1,
      .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 3, m 2, p 1, m 4, p 3, m 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 5, .cycle 8, .braid 0 0 0], .flype 12 2 3 false, .flype 6 2 4 true,
      .fixed 5 [.cycle 3, .exposeCycle 2, .braid 3 3 3, .cycle 4, .braid 0 0 3, .cycle 2, .braid 0 1
      2, .cycle 1, .braid 0 0 2, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, m 1, m 1, m 0, m 3, p 2, m 1, m 4, p 3, m 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1,
      .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 3, p 2, m 1, m 3, p 4, m 3, m 2, p 4],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1,
      .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, m 3, p 2, m 1, m 3, m 4, p 3, p 2, m 4],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1,
      .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 3, p 2, p 1, m 3, m 4, p 3, m 2, m 4],
    [.fixed 5 [.cycle 10, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      1, .exposeCycle 1, .cycle 4, .exposeCycle 1, .exposeCycle 1, .cycle 5, .exposeCycle 1, .cycle
      11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12, .insert 0
      .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 7, .exposeCycle 1, .cycle 11,
      .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 3, .insert 0 .negative, .cycle 1, .exposeCycle
      1, .cycle 1, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 0 .positive, .cycle 2, .exposeCycle 1, .cycle 15, .cancel 0 0, .cycle 13, .exposeCycle
      1, .cycle 11, .exposeCycle 1, .braid 0 0 0, .cycle 13, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 11,
      .insert 2 .positive, .cycle 1, .exposeCycle 1, .cancel 0 0, .braid 0 0 0, .cycle 14, .cancel 0
      0, .cycle 1, .insert 2 .negative, .cycle 2, .exposeCycle 1, .cycle 13, .cancel 0 0, .cycle 1],
      .trim 12 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 3, m 2, m 1, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1,
      .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 3, p 2, m 1, m 3, m 2, p 4, m 3, p 4],
    [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1,
      .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, m 1, p 4, m 3, p 4, m 3, p 2, m 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 1, m 0, m 2, p 1, m 4, p 3, m 4, m 3, p 2, m 3],
    [.fixed 5 [.cycle 8, .braid 0 0 0], .flype 12 2 3 false, .flype 6 2 4 true, .fixed 5 [.cycle 3,
      .exposeCycle 2, .braid 3 3 3, .cycle 4, .braid 0 0 3, .cycle 2, .braid 0 1 2, .cycle 1, .braid 0
      0 2, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 1, m 4, p 3, m 4, m 3, p 2, m 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 1, m 0, p 2, m 1, p 3, p 4, m 3, p 2, p 4, p 3],
    [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
      0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33232_2_checked : checkDetectionReplayTable replay33232_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
