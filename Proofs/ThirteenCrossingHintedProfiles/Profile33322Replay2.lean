import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33322_2 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, p 2, p 3, m 2, p 1, m 0, p 1, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 4, .braid 0 0 4, .cycle 3, .exposeCycle 4, .cycle 2,
      .braid 0 0 1, .cycle 2, .braid 1 1 2, .cycle 3, .braid 0 0 5, .cycle 1, .braid 0 0 5], .trim 1
      false]),
   ([p 0, p 0, p 1, m 2, p 3, p 2, m 1, p 0, m 1, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 10, .exposeCycle 3, .cycle 2, .braid 0 0 1, .cycle 11,
      .exposeCycle 2, .cycle 1, .braid 0 0 2, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, m 1, m 0, m 4, p 3, m 2, p 1, m 2, m 4, p 3],
    [.fixed 5 [.cycle 10, .exposeCycle 3, .cycle 10, .exposeCycle 4, .cycle 2, .braid 1 1 2, .cycle
      2, .braid 0 5 5], .flype 3 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 3, .braid 2 3 4],
      .exchange 1 8 false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, m 2, m 1, m 1, p 0, p 4, m 3, p 2, m 1, p 2, p 4, m 3],
    [.fixed 5 [.cycle 8, .exposeCycle 3, .cycle 2, .braid 0 0 2, .cycle 2, .braid 0 5 5], .flype 3 2
      4 true, .fixed 5 [.cycle 3, .exposeCycle 3, .braid 2 3 4], .exchange 1 8 false, .fixed 5 [.braid
      0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, m 2, m 1, m 1, p 0, m 3, p 2, m 1, p 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 7, .exposeCycle 3, .cycle 2, .braid 0 0 3, .cycle 2, .braid 0 0 5], .flype 3 2
      4 true, .fixed 5 [.cycle 3, .exposeCycle 3, .braid 2 3 4], .exchange 1 8 false, .fixed 5 [.braid
      0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, p 2, m 1, m 1, m 0, p 3, m 2, p 1, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 9, .exposeCycle 4, .cycle 10, .exposeCycle 4, .cycle 2, .braid 1 1 3, .cycle 2,
      .braid 0 1 5], .flype 3 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 3, .braid 2 3 4], .exchange 1
      8 false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0, p 0, m 2, m 1, m 1, m 0, m 2, p 1, m 4, p 3, p 2, m 4, p 3],
    [.fixed 5 [.cycle 10, .exposeCycle 1, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2,
      .exposeCycle 3, .cycle 12, .exposeCycle 2, .braid 1 1 7, .cycle 1, .braid 0 0 7], .trim 1 false]),
   ([p 0, p 0, m 2, m 1, m 1, m 0, p 2, m 1, m 4, p 3, p 2, m 4, p 3],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, p 1, p 1, m 0, m 2, m 1, m 4, p 3, p 2, m 4, p 3],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 1, m 0, p 2, p 1, m 4, p 3, m 2, m 4, p 3],
    [.fixed 5 [.cycle 5, .exposeCycle 1, .cycle 6, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle
      11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12, .insert 0
      .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 10, .insert 1 .positive,
      .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 9, .braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, p 2, m 1, m 1, m 0, m 2, m 1, m 4, p 3, m 2, m 4, p 3],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, m 1, p 0, p 2, m 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 10, .exposeCycle 3, .cycle 12, .exposeCycle 2, .braid 1 1 2, .cycle 11, .braid
      0 0 0, .cycle 2, .exposeCycle 3, .cycle 12, .exposeCycle 2, .braid 1 1 7, .cycle 1, .braid 0 0
      7], .trim 1 false]),
   ([p 0, p 0, m 2, p 1, p 1, m 0, p 2, m 1, p 4, m 3, m 2, p 4, m 3],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, p 2, m 1, m 1, p 0, p 2, m 1, m 3, m 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 9, .exposeCycle 4, .cycle 12, .exposeCycle 2, .braid 1 1 3, .cycle 11,
      .exposeCycle 5, .braid 0 0 0, .cycle 6, .exposeCycle 7, .cycle 5, .exposeCycle 2, .cycle 1,
      .exposeCycle 2, .braid 1 1 1, .cycle 1, .braid 0 0 1], .trim 1 false]),
   ([p 0, p 0, m 2, p 1, p 1, m 0, p 2, m 1, m 3, m 2, p 4, m 3, p 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 1, m 0, m 2, p 1, p 3, p 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 9, .exposeCycle 1, .braid 0 0 3], .flype 4 2 4 true, .fixed 5 [.cycle 3,
      .exposeCycle 2, .braid 3 3 3, .cycle 2, .exposeCycle 1, .braid 1 1 4, .cycle 2, .braid 0 1 3,
      .cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 2], .trim 1 false]),
   ([p 0, p 0, m 2, m 1, m 1, m 0, p 2, m 1, p 3, p 2, m 4, p 3, m 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, p 1, p 1, m 0, m 2, m 1, p 3, p 2, m 4, p 3, m 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true]),
   ([p 0, p 0, m 2, m 1, m 1, m 0, p 2, p 1, p 3, m 2, m 4, p 3, m 4],
    [.fixed 5 [.cycle 5, .exposeCycle 1, .cycle 6, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle
      11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 11, .exposeCycle 1, .cycle 12, .insert 0
      .positive, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 10, .insert 1 .positive,
      .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 9, .braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, p 0, p 2, m 1, m 1, m 0, m 2, m 1, p 3, m 2, m 4, p 3, m 4],
    [.flype 0 2 5 true, .fixed 5 [.cycle 4, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid
      0 0 0], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33322_2_checked : checkDetectionReplayTable replay33322_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
