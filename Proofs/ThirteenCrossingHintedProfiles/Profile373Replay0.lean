import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_0 : ShorteningTable 3 :=
  [([p 0,p 0,m 1,m 2,m 1,m 1,m 2,p 1,p 1,p 1,m 0,p 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,m 1,p 2,p 1,m 0,p 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 1,p 2,m 1,m 1,m 1,m 2,p 1,m 0,p 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,p 2,m 1,m 1,m 1,m 2,m 1,p 0,m 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,m 1,m 1,m 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,p 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 1,m 1,p 2,p 1,p 1,p 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 1,m 1,p 2,p 1,p 1,m 2,m 1,p 0,m 1,m 2],
    [.fixed 3 [.cycle 7, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,m 1,m 1,p 0,m 1,m 2,p 1,p 1,m 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 1,p 1,m 0,p 1,m 2,m 1,m 1,m 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 9,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 8,.exposeCycle 1,.cycle 14,.cycle 4,.insert 0
     .positive,.cycle 13,.cycle 3,.exposeCycle 1,.cycle 16,.cycle 14,.cycle 1,.braid 0 0 0,.cycle 16,
     .cycle 5,.exposeCycle 1,.cycle 16,.cycle 4,.insert 0 .positive,.cycle 15,.cycle 3,.exposeCycle
     1,.cycle 18,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18, .cycle 5,.cancel 0 0, .cycle 6,.braid 0 0
     0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 3,.braid 0 0 0,.cycle 14, .cycle 5,.braid 0
     0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 3,.braid 0 0 0,.cycle 14, .cycle
     5,.cancel 0 0, .cycle 4,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 3,.braid
     0 0 0,.cycle 12, .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle
     3,.braid 0 0 0,.cycle 12, .cycle 5,.cancel 0 0, .cycle 2,.insert 0 .positive,.cycle 13,.braid 0
     0 0, .cycle 15,.insert 0 .negative,.cycle 2,.cycle 16,.insert 1 .negative,.cycle 3,.cycle
     17,.insert 2 .negative,.cycle 4,.cycle 18,.cycle 14,.braid 0 0 0,.cycle 7,.cycle 13,.exposeCycle
     1,.cycle 20,.cycle 8,.cycle 16,.exposeCycle 1,.cycle 20,.cycle 5,.cycle 14,.braid 0 0 0,.cycle
     7,.cycle 17,.cancel 0 0,.cycle 2,.cycle 16,.cancel 0 0,.cycle 1,.cycle 9,.braid 0 0 0,.cycle
     8,.cycle 8,.exposeCycle 1,.cycle 16,.cycle 9,.cycle 11,.exposeCycle 1,.cycle 16,.cycle 6,.cycle
     9,.braid 0 0 0,.cycle 8,.cycle 12,.cancel 0 0,.cycle 3,.cycle 11,.cancel 0 0,.cycle 2,.cycle
     7,.exposeCycle 1,.cycle 12,.cycle 6,.cycle 8,.braid 0 0 0,.cycle 5,.cycle 7,.insert 1
     .negative,.cycle 8,.cycle 8,.insert 2 .negative,.cycle 9,.cycle 3,.braid 0 0 0,.cycle 14,.cycle
     5,.cancel 0 0,.cycle 10,.cycle 4,.cancel 0 0,.cycle 9,.cycle 4,.insert 1 .negative,.cycle
     11,.cycle 5,.insert 2 .negative,.cycle 12,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1,.cancel 0
     0,.cycle 12,.cancel 0 0,.cycle 3,.cycle 3], .trim 10 true, .fixed 2 [.cycle 2,.cycle 7,.cancel 0
     0,.cycle 1,.cycle 6,.cancel 0 0,.cycle 6,.insert 1 .positive,.cycle 2,.cycle 7,.insert 0
     .positive,.cycle 3,.cycle 8,.cycle 7,.cancel 0 0,.cycle 1,.cycle 4,.cancel 0 0,.cycle 2,.cycle
     5,.insert 1 .positive,.cycle 3,.cycle 6,.insert 0 .positive,.cycle 4,.cycle 4,.braid 0 0
     0,.cycle 6,.cycle 3,.cancel 0 0,.cycle 5,.cycle 4,.insert 1 .positive,.cycle 6,.cycle 5,.insert
     0 .positive,.cycle 7,.cycle 3,.braid 0 0 0,.cycle 9,.cycle 2,.braid 0 0 0,.cycle 10,.cycle
     1,.cancel 0 0,.cycle 9,.cancel 0 0]]),
   ([p 0,p 1,m 0,p 1,p 2,p 1,p 1,m 2,m 1,p 0,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,m 1,p 0,m 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,m 0,p 1,p 2,m 1,m 1,m 2,p 1,m 0,p 1,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,m 0,p 1,m 2,m 1,m 1,m 2,p 1,m 0,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 4, .braid 0 0 0,
     .cycle 11, .cancel 0 1]]),
   ([p 0,p 1,m 0,p 1,p 2,p 1,p 1,p 2,m 1,p 0,m 1,m 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,m 0,p 1,p 2,m 1,m 1,m 1,p 0,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 1,m 0,p 1,p 2,m 1,m 1,m 1,m 0,m 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 1,m 0,p 1,m 2,m 1,m 1,m 1,m 0,m 2,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 4, .braid 0 0 0,
     .cycle 11, .cancel 0 1]]),
   ([p 0,m 1,p 0,m 1,m 2,p 1,p 1,p 1,m 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 1,m 0,p 1,p 1,p 2,m 1,m 1,m 0,m 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 1,m 0,p 1,p 1,m 2,m 1,m 1,m 0,m 2,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 5, .braid 0 0 0,
     .cycle 12, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,m 1,p 0,m 1,m 1,m 2,p 1,p 1,m 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,p 2,p 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,p 2,m 1,m 1,m 2,m 1,p 0,m 1,m 2,p 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 1,m 2,p 1,p 1,p 2,p 1,m 0,p 1,m 2,m 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,m 2,m 1],
    [.fixed 3 [.cycle 6, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,m 2,m 1,m 1,m 2,p 1,m 0,p 1,m 2,m 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 10,
     .cancel 0 2]]),
   ([p 0,p 0,p 1,p 1,p 2,m 1,m 1,m 2,m 1,p 0,m 1,m 2,m 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,p 1,p 2,m 1,m 1,m 0,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 1,p 1,m 2,m 1,m 1,m 0,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,p 1,p 1,p 2,m 1,m 1,p 0,m 1,m 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,p 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,m 2,m 1,m 1,m 1,m 0,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 1,p 2,m 1,m 1,m 1,m 0,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 0,m 1,m 1,m 2,p 1,p 1,p 1,p 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 0,p 1,p 1,p 1,m 2,m 1,m 1,p 0,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10,
     .cancel 0 2]]),
   ([p 0,p 0,m 1,m 1,m 1,m 2,p 1,p 1,m 0,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 1,m 1,p 2,p 1,p 1,m 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10,
     .cancel 0 2]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_0_checked : checkDetectionReplayTable shortenings373_0 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
