import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings553_4 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,p 0,m 1,p 0,m 2,m 1,m 1,p 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 5,.exposeCycle 1,.cycle 12, .cycle 12,.insert 2 .negative], .flype 11 4 8 true,
     .fixed 3 [.exposeCycle 1,.cycle 14, .cycle 14,.cancel 0 0, .cycle 9,.cycle 2,.insert 1
     .positive,.cycle 13,.braid 0 0 0, .cycle 15,.insert 2 .positive,.cycle 2,.cycle 16,.insert 1
     .positive,.cycle 3,.cycle 17,.insert 0 .positive,.cycle 4,.cycle 18,.cycle 17,.braid 0 0
     0,.cycle 4,.cycle 19,.exposeCycle 1,.cycle 20,.cycle 2,.cycle 16,.exposeCycle 1,.cycle 20,.cycle
     5,.cycle 17,.braid 0 0 0,.cycle 4,.cycle 15,.exposeCycle 1,.cycle 20,.cycle 6,.cycle 16,.braid 0
     0 0,.cycle 5,.cycle 14,.exposeCycle 1,.cycle 20,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 6,.cycle
     13,.exposeCycle 1,.cycle 20,.cycle 8,.cycle 14,.braid 0 0 0,.cycle 7,.cycle 12,.cancel 0
     0,.cycle 7,.cycle 11,.cancel 0 0,.cycle 6,.cycle 12,.insert 1 .positive,.cycle 7,.cycle
     13,.insert 0 .positive,.cycle 8,.cycle 11,.braid 0 0 0,.cycle 10,.cycle 9,.exposeCycle 1,.cycle
     20,.cycle 12,.cycle 10,.braid 0 0 0,.cycle 11,.cycle 8,.braid 0 0 0,.cycle 13,.cycle
     10,.exposeCycle 1,.cycle 20,.cycle 11,.cycle 7,.braid 0 0 0,.cycle 14,.cycle 9,.exposeCycle
     1,.cycle 20,.cycle 12,.cycle 6,.braid 0 0 0,.cycle 15,.cycle 8,.exposeCycle 1,.cycle 20,.cycle
     13,.cycle 5,.cancel 0 0,.cycle 14,.cycle 7,.insert 1 .positive,.cycle 14,.cycle 5,.braid 0 0
     0,.cycle 16,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0, .cycle
     3], .flype 0 3 11 false, .fixed 3 [.cycle 15, .cycle 15,.insert 0 .negative,.cycle 2,.cycle
     16,.insert 1 .negative,.cycle 3,.cycle 17,.insert 2 .negative,.cycle 4,.cycle 18,.cycle
     15,.braid 0 0 0,.cycle 6,.cycle 17,.cancel 0 0,.cycle 2,.cycle 16,.cancel 0 0,.cycle 1,.cycle
     16,.insert 1 .negative,.cycle 3,.cycle 17,.insert 2 .negative,.cycle 4,.cycle 14,.exposeCycle
     1,.cycle 20,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 6,.cycle 13,.exposeCycle 1,.cycle 20,.cycle
     8,.cycle 14,.braid 0 0 0,.cycle 7,.cycle 12,.exposeCycle 1,.cycle 20,.cycle 9,.cycle 13,.braid 0
     0 0,.cycle 8,.cycle 11,.braid 0 0 0,.cycle 10,.cycle 13,.exposeCycle 1,.cycle 20,.cycle 8,.cycle
     10,.braid 0 0 0,.cycle 11,.cycle 12,.exposeCycle 1,.cycle 20,.cycle 9,.cycle 9,.braid 0 0
     0,.cycle 12,.cycle 11,.exposeCycle 1,.cycle 20,.cycle 10,.cycle 8,.braid 0 0 0,.cycle 13,.cycle
     10,.exposeCycle 1,.cycle 20,.cycle 11,.cycle 5,.braid 0 0 0,.cycle 16,.cycle 7,.cancel 0
     0,.cycle 12,.cycle 7,.insert 2 .negative,.cycle 14,.cycle 4,.braid 0 0 0,.cycle 17,.cycle
     6,.exposeCycle 1,.cycle 20,.cycle 15,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 4,.braid
     0 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0,
     .cycle 12,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11, .cycle 1,.exposeCycle 1,.cycle 12, .cycle
     1,.cycle 1,.braid 0 0 0,.cycle 12, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2 [.cycle
     1,.cycle 10,.cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,p 0,m 2,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,p 2,m 1,m 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 9,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 5,.exposeCycle 1,.cycle 14, .cycle 14,.cycle
     2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle 7,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle
     14,.cycle 10,.braid 0 0 0,.cycle 7,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1], .flype 0 2 8 false,
     .fixed 3 [.cycle 14,.cycle 9,.insert 1 .positive,.cycle 8,.braid 0 0 0,.cycle 7,.braid 0 0
     0,.cycle 10,.cycle 10,.braid 0 0 0,.cycle 7], .flype 3 4 11 true, .fixed 3 [.exposeCycle
     1,.cycle 16,.cycle 1,.insert 1 .negative,.cycle 18,.cycle 2,.insert 2 .negative,.cycle 19,
     .cycle 18,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0, .cycle
     1,.braid 0 0 0,.cycle 14,.cycle 4,.cancel 0 0,.cycle 9,.exposeCycle 1,.cycle 12, .cycle 1,.cycle
     1,.braid 0 0 0,.cycle 12,.exposeCycle 1,.cycle 12,.cycle 3,.exposeCycle 1,.cycle 12,.cycle
     10,.cycle 1,.braid 0 0 0,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 10,.cycle 3,.braid 0 0
     0,.cycle 12,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4], .trim 14 false,
     .fixed 2 [.cycle 3,.cycle 10,.cancel 0 0,.cycle 2,.cycle 9,.cancel 0 0,.cycle 1,.cycle 8,.cancel
     0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,p 0,p 2,m 1,m 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,m 2,m 1,m 1,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 5,.exposeCycle 1,.cycle 12, .cycle 12,.insert 2 .negative], .flype 11 4 8 true,
     .fixed 3 [.exposeCycle 1,.cycle 14, .cycle 14,.cancel 0 0, .cycle 12,.exposeCycle 1,.cycle 12,
     .cycle 1,.cycle 1,.braid 0 0 0,.cycle 12, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2
     [.cycle 1,.cycle 10,.cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 2,m 1,m 1,m 1,m 1,m 2,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1,
     .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings553_4_checked : checkShorteningTable shortenings553_4 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
