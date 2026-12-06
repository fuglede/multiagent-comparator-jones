import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay22342_8 : ShorteningTable 5 :=
  [([p 0, m 1, p 0, p 2, p 3, p 2, m 1, p 4, p 3, m 2, p 3, m 4, m 3],
    [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 10, .cancel 0 2]]),
   ([p 0, m 1, p 0, m 2, p 3, p 2, m 1, p 4, p 3, m 2, p 3, m 4, m 3],
    [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 10, .cancel 0 2]]),
   ([p 0, m 1, p 0, p 2, p 4, p 3, p 2, m 1, p 2, m 3, m 3, p 4, m 3],
    [.fixed 5 [.exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 9, .braid 0 0 2], .flype 12 2 3 false,
      .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0, m 1, p 0, m 2, m 1, p 4, m 3, m 3, m 3, p 2, p 4, m 3, p 2],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 7, .braid 0 0 1, .exposeCycle 6, .cycle 2, .braid 0 0
      0, .exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0
      3 7, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, p 3, m 4, m 3, m 3, p 2, m 3, p 2, m 4],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 6, .braid 0 1 2, .cycle 2, .braid 0 1 1, .exposeCycle
      3, .braid 4 4 4, .cycle 3, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 1 7,
      .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, m 3, m 3, m 3, p 2, p 4, m 3, p 2, p 4],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 6, .braid 0 1 2, .cycle 2, .braid 0 1 1, .exposeCycle
      3, .exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0
      2 7, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, m 4, m 3, p 2, m 3, m 3, m 4, p 3, p 2],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 7, .braid 0 0 1, .exposeCycle 6, .cycle 2, .braid 0 0
      0, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 5 7, .cycle 12, .braid 0 0 0],
      .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 4, m 3, m 3, m 3, p 2, p 4],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 6, .braid 0 1 2, .cycle 2, .braid 0 1 1, .exposeCycle
      3, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 4 7, .cycle 12, .braid 0 0 0],
      .trim 1 true]),
   ([p 0, m 1, p 0, m 2, m 1, m 3, p 2, m 3, m 3, m 4, p 3, p 2, m 4],
    [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 6, .braid 0 1 2, .cycle 2, .braid 0 1 1, .exposeCycle
      3, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 4 7, .cycle 12, .braid 0 0 0],
      .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay22342_8_checked : checkDetectionReplayTable replay22342_8 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
