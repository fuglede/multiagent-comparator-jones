import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33232_0 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, p 4, m 3, p 4, m 3, p 2, m 1, p 0, m 1, m 3, p 2],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 3, .exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0
      0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 3, m 4, p 3, m 2, m 1, p 0, m 1, m 4, p 3, p 2],
    [.fixed 5 [.cycle 11, .braid 0 0 3, .cycle 2, .exposeCycle 4, .cycle 1, .exposeCycle 3, .cycle 2,
      .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 3, .cycle
      12, .exposeCycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 7], .trim 1 false]),
   ([p 0, p 0, p 1, m 3, p 4, m 3, p 2, m 1, p 0, m 1, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11,
      .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 3, p 4, m 3, m 2, p 1, m 0, p 1, p 4, p 3, m 2],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11,
      .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 3, m 4, p 3, m 2, p 1, m 0, p 1, m 4, m 3, m 2],
    [.fixed 5 [.cycle 12, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1,
      .cycle 12, .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 4,
      .exposeCycle 1, .cycle 11, .exposeCycle 1, .insert 2 .positive, .cycle 13, .braid 0 0 0, .cycle
      14, .cancel 0 0, .cycle 4, .exposeCycle 1, .cycle 7, .exposeCycle 1, .cycle 3, .exposeCycle 1,
      .cycle 11, .exposeCycle 1, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 14, .cancel 0 0,
      .cycle 2], .trim 12 false]),
   ([p 0, p 0, p 1, p 3, m 4, p 3, p 2, m 1, p 0, m 1, m 4, m 3, m 2],
    [.fixed 5 [.cycle 11, .braid 0 0 3, .cycle 2, .exposeCycle 4, .cycle 1, .exposeCycle 3, .cycle 2,
      .braid 0 0 0, .cycle 5, .exposeCycle 1, .braid 0 0 0], .trim 1 false]),
   ([p 0, p 0, p 1, m 3, p 4, m 3, p 2, m 1, p 0, m 1, m 3, p 2, p 4],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11,
      .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 4, p 3, m 2, m 1, p 0, m 1, p 3, m 4, p 3, p 2],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 8, .exposeCycle 1,
      .braid 0 0 2, .cycle 11, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12,
      .cancel 0 0]]),
   ([p 0, p 0, p 1, p 4, m 3, p 2, m 1, p 0, m 1, m 3, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2,
      .cycle 1, .braid 0 0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 3, p 2, m 1, p 0, m 1, p 4, m 3, p 4, m 3, p 2],
    [.fixed 5 [.exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0
      1, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, p 1, m 3, p 2, m 1, p 0, m 1, m 3, p 4, m 3, p 2, p 4],
    [.fixed 5 [.exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0
      0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 3, m 2, m 1, p 0, m 1, p 3, m 4, p 3, p 2, m 4],
    [.fixed 5 [.exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 8, .exposeCycle 1, .braid 0 0 2, .cycle
      11, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 3, p 2, m 1, p 0, m 1, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0
      0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 3, p 2, m 1, p 0, m 1, m 3, p 2, p 4, m 3, p 4],
    [.fixed 5 [.exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0
      0 1, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 2, m 1, p 0, m 1, p 4, m 3, p 4, m 3, p 2, m 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0 1, .cycle 11,
      .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, m 2, p 1, m 0, p 1, m 3, p 4, m 3, m 2, p 4, p 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12,
      .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 2, m 1, p 0, m 1, p 3, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 8, .exposeCycle 1, .braid 0 0 2, .cycle 11, .braid 0 0
      0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 2, p 1, m 0, p 1, m 3, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 4, .braid 3 3 3, .cycle 7, .braid 0 0 4], .exchange 1 8 false, .fixed 5 [.braid
      0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, p 1, p 2, m 1, p 0, m 1, m 3, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12,
      .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 2, p 1, m 0, p 1, m 3, m 4, p 3, m 2, m 4, p 3],
    [.fixed 5 [.cycle 4, .braid 3 3 3, .cycle 7, .braid 0 0 4], .exchange 1 8 false, .fixed 5 [.braid
      0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, p 1, p 2, m 1, p 0, m 1, m 3, p 4, m 3, p 2, p 4, m 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12,
      .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 2, m 1, p 0, m 1, p 3, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 8, .exposeCycle 1, .braid 0 0 2, .cycle 11, .braid 0 0
      0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, p 1, m 2, p 1, m 0, p 1, p 3, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 12, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1,
      .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12,
      .insert 0 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 5, .exposeCycle 1,
      .exposeCycle 1, .cycle 5, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1,
      .cycle 11, .exposeCycle 1, .insert 2 .positive, .cycle 13, .braid 0 0 0, .cycle 14, .cancel 0 0,
      .cycle 6, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 5,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 3, .exposeCycle 1, .cycle 11,
      .exposeCycle 1, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 14, .cancel 0 0, .cycle 2],
      .trim 12 false]),
   ([p 0, p 0, p 1, p 2, m 1, p 0, m 1, p 3, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12,
      .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, p 2, m 1, p 0, m 1, m 3, p 4, m 3, p 2, m 3, p 4],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 3, .cycle 5, .braid 0 0 1, .cycle 10,
      .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, p 1, p 2, m 1, p 0, m 1, p 4, m 3, p 2, m 3, p 4, m 3],
    [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 12,
      .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 2, m 1, p 0, m 1, m 3, p 2, m 4, p 3, m 4, p 3],
    [.fixed 5 [.cycle 6, .exposeCycle 1, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .cycle 3, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12, .insert 3 .negative, .cycle 1,
      .cancel 0 0, .cycle 3, .exposeCycle 1, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
      .cycle 6, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 9, .braid
      0 0 0, .cycle 3, .insert 2 .negative, .cycle 1, .exposeCycle 1, .cycle 12, .cancel 0 0, .cycle
      1, .insert 3 .positive, .cycle 13, .braid 0 0 0, .cycle 3, .insert 2 .positive, .cycle 1, .braid
      0 0 0, .cycle 15, .exposeCycle 1, .cycle 13, .exposeCycle 1, .braid 0 0 0, .cycle 15, .insert 2
      .negative, .cycle 1, .exposeCycle 1, .cycle 2, .braid 0 0 0, .cycle 18, .exposeCycle 1, .cycle
      2, .exposeCycle 1, .cycle 14, .cancel 0 0, .cycle 16, .cancel 0 0, .cycle 1, .insert 2
      .positive, .cycle 2, .exposeCycle 1, .cycle 15, .cancel 0 0, .cycle 12, .braid 0 0 0, .cycle 4],
      .trim 14 false, .fixed 4 [.cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 13, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33232_0_checked : checkDetectionReplayTable replay33232_0 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
