import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings544_0 : ShorteningTable 3 :=
  [([p 0,p 0,m 1,m 0,m 2,m 2,m 1,m 1,p 0,p 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 8, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 1,p 0,p 0,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 1,m 0,m 0,p 2,p 2,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,p 1,p 1,m 0,m 0,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 1,m 0,m 0,p 1,p 2,p 2,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 1,m 0,m 0,m 1,p 2,p 2,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,p 1,p 1,m 0,m 0,p 1,m 2,m 2,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,p 1,p 1,m 0,m 0,m 1,m 2,m 2,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 0,m 2,p 1,m 0,m 2,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,p 0,m 1,m 0,p 2,m 1,p 2,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 2,p 1,m 2,m 1,p 0,m 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 0,p 0,p 1,m 2,m 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.flype 0 4 9 true, .fixed 3 [.cycle 6, .exposeCycle 4, .cycle 3, .braid 0 0 1, .cycle 2, .braid
     0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,p 1,m 2,p 1,m 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,p 1,p 1,m 0,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,m 1,m 0,m 2,m 2,m 1,m 0,m 0,p 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 0,m 0,p 1,p 2,p 2,m 1,p 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.insert 1 .negative, .cycle 1,.braid 0 0
     0,.cycle 2,.cancel 0 0,.cycle 11,.insert 1 .negative, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0
     0,.cycle 11, .cycle 1,.cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 0,m 0,p 1,p 2,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0
     1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,m 0,p 2,m 1,p 0,p 0,p 1,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 10,.cycle 1,.braid 0 0 0,.cycle 12, .cycle
     1,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,p 0,p 0,p 1,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,p 0,p 0,m 1,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 0,m 0,m 1,p 2,p 2,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,p 1,m 0,m 0,p 1,m 2,m 2,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 2,m 2,m 1,p 0,m 1,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 2,m 2,p 1,m 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 0,m 1,m 2,m 2,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,p 0,p 2,p 1,m 0,p 1,m 2,m 2,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 2,m 2,m 1,p 0,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 12], .flype 0 3 9
     false, .fixed 3 [.cycle 15, .exposeCycle 1,.cycle 14, .cycle 14,.cancel 0 0, .cycle 4,.insert 2
     .negative,.cycle 11, .cycle 5,.cycle 2,.insert 2 .negative,.cycle 15, .cycle 3,.cycle 2,.insert
     2 .negative,.cycle 17, .cycle 3,.cancel 0 0, .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle
     1,.cycle 16,.cycle 15,.cycle 3,.braid 0 0 0,.cycle 14, .cycle 5,.braid 0 0 0,.cycle 2,.cancel 0
     0,.cycle 13, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11, .cycle 6,.exposeCycle
     1,.cycle 12,.cycle 1,.braid 0 0 0,.cycle 12,.cycle 3,.cancel 0 0,.cycle 8,.cycle 2,.exposeCycle
     1,.cycle 10,.cycle 9]]),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,p 0,m 1,m 1,m 2,m 2,m 2],
    [.fixed 3 [.cycle 4,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 1,.insert 2 .negative, .cycle 10,.cycle 4,.insert
     2 .negative,.cycle 13, .cycle 5,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cancel 0 0,
     .cycle 8,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 3,.braid 0 0 0,.cycle
     14, .cycle 5,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 1,.braid 0 0 0,.cycle 2,.cancel
     0 0,.cycle 11, .cycle 6,.exposeCycle 1,.cycle 12,.cycle 1,.braid 0 0 0,.cycle 12,.cycle
     3,.cancel 0 0,.cycle 8,.cycle 2,.exposeCycle 1,.cycle 10,.cycle 9]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,p 1,m 0,m 2,p 1,m 2,m 2,p 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 7, .braid 0 0 4], .flype 3 4 6 true, .fixed 3 [.braid 0
     0 1, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,m 1,m 2,m 2,m 2,p 1,m 2,p 1],
    [.flype 7 3 4 false, .fixed 3 [.cycle 12, .braid 0 0 0], .flype 2 4 11 false, .fixed 3 [.cycle
     11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,m 1,m 2,p 1,m 2,m 2,m 2,p 1],
    [.fixed 3 [.cycle 6, .braid 0 0 0], .flype 2 4 11 false, .fixed 3 [.cycle 11, .braid 0 0 0,
     .cycle 2, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings544_0_checked : checkShorteningTable shortenings544_0 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
