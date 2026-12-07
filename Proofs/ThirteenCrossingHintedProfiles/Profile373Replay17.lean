import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_17 : ShorteningTable 3 :=
  [([p 0,p 0,p 1,m 0,p 1,m 2,m 1,m 1,p 2,p 1,p 1,p 2,m 1],
    [.fixed 3 [.cycle 7, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,m 2,m 1,m 1,m 2,p 1,p 1,p 2,m 1],
    [.fixed 3 [.cycle 7, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,p 1,p 1,p 2,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,p 1,p 1,m 2,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 1,m 2,m 1,m 1,m 1,m 1,p 2,p 2,p 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,p 1,p 2,m 1,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,p 2,m 1,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,m 0,p 2,p 1,p 1,m 2,m 1,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 6, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,m 1,m 1,m 2,m 1,m 1,m 1,p 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,p 1,p 1,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 1,m 2,p 1,p 1,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 1,m 1,m 1,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 1,m 1,m 1,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,m 0,m 2,m 1,m 1,m 1,m 1,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,m 2,m 1,m 1,m 1,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,m 1,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 1,m 2,m 1,m 1,m 1,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_17_checked : checkDetectionReplayTable shortenings373_17 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
