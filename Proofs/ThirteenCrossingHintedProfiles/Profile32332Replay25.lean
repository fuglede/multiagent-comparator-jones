import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay32332_25 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, m 0, p 2, p 3, p 2, p 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, p 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, p 2, p 3, p 2, m 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 4, m 3, m 2, p 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, p 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, p 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, m 2, m 3, m 2, p 1, m 4, p 3, p 2, m 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .braid 2 2 2, .cycle 4, .braid 0 1 1,
      .cycle 11, .exposeCycle 2, .braid 1 1 5], .trim 1 false]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, m 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 3, m 2, m 1, m 4, p 3, p 2, m 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, p 2, p 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, p 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, p 0, m 2, m 3, p 2, p 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 0, m 2, p 3, m 2, p 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, m 2, p 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, p 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 9, .cancel 0 3]]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, p 1, m 0, m 2, p 3, m 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1,
      .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, m 3, m 2, m 1, m 4, p 3, m 2, m 4, m 3],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]),
   ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, m 1, p 3, p 2, p 4, m 3, p 4],
    [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay32332_25_checked : checkDetectionReplayTable replay32332_25 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
