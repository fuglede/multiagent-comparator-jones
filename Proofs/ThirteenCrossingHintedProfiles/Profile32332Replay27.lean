import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_27 : ShorteningTable 5 :=
  [([p 0, p 0, m 1, m 0, p 2, p 4, m 3, m 2, p 1, m 2, p 3, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 4, m 3, m 2, p 1, m 2, p 3, p 4, m 3],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0
      6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, p 4, p 3, p 2, m 1, p 2, m 3, p 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 4, m 3, p 2, m 1, p 2, m 3, p 4, m 3],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0
      6], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 2, p 4, p 3, m 2, p 1, m 2, m 3, p 4, m 3],
    [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0
      6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, p 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 3, m 2, p 1, m 2, p 4, m 3, p 4, p 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1,
      .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 2, m 3, m 2, p 1, m 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, m 3, m 2, p 1, m 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, p 1, m 2, p 4, m 3, p 4, p 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 2, p 4, m 3, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, p 2, p 4, m 3, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, p 0, p 2, p 3, m 2, p 1, m 2, p 4, m 3, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, p 2, m 1, p 2, m 4, p 3, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, m 4, p 3, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, m 1, p 2, m 4, p 3, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, p 2, m 4, p 3, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, p 0, m 2, p 3, m 2, p 1, m 2, m 4, p 3, m 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1,
      .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, p 1, m 2, m 4, p 3, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, p 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, p 2, p 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 3, m 2, p 1, m 2, p 3, p 4, m 3, p 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1,
      .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, p 2, m 3, m 2, p 1, m 2, p 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 6, .braid 0 0 0], .flype 2 2 11 false, .fixed 5 [.cycle
      11, .braid 0 0 0, .cycle 2, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, m 3, m 2, p 1, m 2, p 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, p 1, m 2, p 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 2, m 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, p 2, m 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 2, p 3, m 2, p 1, m 2, m 3, p 4, m 3, p 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, p 2, m 1, p 2, m 3, m 4, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, m 3, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, m 1, p 2, m 3, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, p 2, m 3, m 4, p 3, m 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, p 3, m 2, p 1, m 2, m 3, m 4, p 3, m 4],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1,
      .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, p 1, m 2, m 3, m 4, p 3, m 4],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, p 4, m 3, p 4, p 3, m 2, p 1, m 2, p 3, m 2],
    [.fixed 5 [.exposeCycle 4, .braid 4 4 4], .flype 3 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2,
      .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 4, p 3, m 4, m 3, m 2, p 1, m 2, p 3, m 2],
    [.fixed 5 [.exposeCycle 4, .braid 4 4 4], .flype 3 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2,
      .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 3, p 4, m 3, p 2, m 1, p 2, p 4, p 3, p 2],
    [.fixed 5 [.cycle 11, .braid 0 0 4, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, m 1, p 0, m 3, p 4, m 3, m 2, p 1, m 2, p 4, p 3, p 2],
    [.fixed 5 [.cycle 10, .exposeCycle 3, .cycle 1, .braid 0 0 3, .cycle 11, .exposeCycle 2, .braid 1
      1 5], .trim 1 false]),
   ([p 0, p 0, p 1, m 0, m 3, p 4, m 3, p 2, m 1, p 2, p 4, m 3, m 2],
    [.fixed 5 [.cycle 11, .braid 0 0 4, .cycle 11, .cancel 0 1]]),
   ([p 0, p 0, m 1, m 0, m 3, p 4, m 3, p 2, m 1, p 2, p 3, p 2, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]),
   ([p 0, p 0, m 1, p 0, m 3, p 4, m 3, m 2, p 1, m 2, p 3, p 2, p 4],
    [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 7, .braid 0 0 0, .cycle 9, .braid 1 1 2, .cycle
      3, .braid 0 0 5, .cycle 1, .braid 0 0 5], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 3, p 4, m 3, p 2, m 1, p 2, m 3, m 2, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .braid 0 0 4, .cycle 3,
      .exposeCycle 4], .flype 11 2 11 false, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 4]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_27_checked : checkDetectionReplayTable replay32332_27 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
