import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings472_3 : ShorteningTable 3 :=
  [([p 0,m 1,p 0,m 1,m 1,m 1,m 0,m 2,p 1,m 0,p 1,p 1,p 2],
    [.fixed 3 [.cycle 9,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle
     2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16, .cycle
     1,.cancel 0 0, .cycle 6], .flype 0 1 8 false, .fixed 3 [.cycle 15, .cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 4,.insert 2 .negative,.cycle 15, .cycle 5,.cycle 4,.insert
     2 .negative,.cycle 17, .cycle 5,.cancel 0 0, .cycle 19,.insert 2 .positive,.cycle 2,.cycle
     20,.insert 1 .positive,.cycle 3,.cycle 21,.insert 0 .positive,.cycle 4,.cycle 22,.cycle
     21,.cancel 0 0,.cycle 2,.cycle 20,.cancel 0 0,.cycle 1,.cycle 16,.cancel 0 0,.cycle 3,.cycle
     15,.cancel 0 0,.cycle 2,.cycle 11,.cancel 0 0,.cycle 4,.cycle 13,.insert 1 .positive,.cycle
     4,.cycle 11,.braid 0 0 0,.cycle 6,.cycle 8,.exposeCycle 1,.cycle 16,.cycle 9,.cycle 9,.braid 0 0
     0,.cycle 8,.cycle 7,.braid 0 0 0,.cycle 10,.cycle 9,.exposeCycle 1,.cycle 16,.cycle 8,.cycle
     6,.braid 0 0 0,.cycle 11,.cycle 8,.exposeCycle 1,.cycle 16,.cycle 9,.cycle 5,.braid 0 0 0,.cycle
     12,.cycle 7,.exposeCycle 1,.cycle 16,.cycle 10,.cycle 4,.exposeCycle 1,.cycle 16,.cycle
     13,.cycle 5,.braid 0 0 0,.cycle 12,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 5,.exposeCycle
     1,.cycle 16,.cycle 12,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0,
     .cycle 2], .flype 0 3 9 false, .fixed 3 [.cycle 11, .cycle 11,.insert 0 .negative,.cycle
     2,.cycle 12,.insert 1 .negative,.cycle 3,.cycle 13,.insert 2 .negative,.cycle 4,.cycle 14,.cycle
     13,.braid 0 0 0,.cycle 4,.cycle 15,.exposeCycle 1,.cycle 16,.cycle 2,.cycle 12,.exposeCycle
     1,.cycle 16,.cycle 5,.cycle 13,.braid 0 0 0,.cycle 4,.cycle 11,.exposeCycle 1,.cycle 16,.cycle
     6,.cycle 12,.braid 0 0 0,.cycle 5,.cycle 10,.exposeCycle 1,.cycle 16,.cycle 7,.cycle 11,.braid 0
     0 0,.cycle 6,.cycle 9,.cancel 0 0,.cycle 6,.cycle 9,.insert 0 .negative,.cycle 8,.cycle
     10,.insert 1 .negative,.cycle 9,.cycle 11,.insert 2 .negative,.cycle 10,.cycle 8,.cancel 0
     0,.cycle 11,.cycle 8,.insert 0 .negative,.cycle 13,.cycle 9,.insert 1 .negative,.cycle 14,.cycle
     10,.insert 2 .negative,.cycle 15,.cycle 5,.braid 0 0 0,.cycle 20,.cycle 7,.cancel 0 0,.cycle
     16,.cycle 6,.cancel 0 0,.cycle 15,.cycle 6,.insert 1 .negative,.cycle 17,.cycle 7,.insert 2
     .negative,.cycle 18,.cycle 4,.braid 0 0 0,.cycle 21,.cycle 6,.exposeCycle 1,.cycle 24,.cycle
     19,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.cycle 4,.braid 0 0 0,.cycle 21,.cycle 2,.cancel
     0 0,.cycle 21,.cycle 1,.cancel 0 0,.cycle 20,.cancel 0 0, .cycle 18,.insert 1 .negative, .cycle
     1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 17, .cycle 19,.insert 2 .positive,.cycle 2,.cycle
     20,.insert 1 .positive,.cycle 3,.cycle 21,.insert 0 .positive,.cycle 4,.cycle 22,.cycle
     21,.braid 0 0 0,.cycle 4,.cycle 23,.exposeCycle 1,.cycle 24,.cycle 2,.cycle 20,.braid 0 0
     0,.cycle 5,.cycle 22,.exposeCycle 1,.cycle 24,.cycle 3,.cycle 19,.braid 0 0 0,.cycle 6,.cycle
     21,.exposeCycle 1,.cycle 24,.cycle 4,.cycle 18,.braid 0 0 0,.cycle 7,.cycle 20,.exposeCycle
     1,.cycle 24,.cycle 5,.cycle 17,.cancel 0 0,.cycle 6,.cycle 16,.cancel 0 0,.cycle 5,.cycle
     12,.cancel 0 0,.cycle 7,.cycle 11,.cancel 0 0,.cycle 6,.cycle 7,.cancel 0 0,.cycle 8,.cycle
     9,.insert 1 .positive,.cycle 8,.cycle 7,.braid 0 0 0,.cycle 10,.cycle 4,.braid 0 0 0,.cycle
     13,.cycle 6,.exposeCycle 1,.cycle 16,.cycle 11,.cycle 3,.exposeCycle 1,.cycle 16,.cycle
     14,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1,.cancel 0 0,.cycle
     12,.cancel 0 0, .cycle 7], .flype 0 4 5 false, .fixed 3 [.cycle 11, .cycle 11,.insert 0
     .negative,.cycle 2,.cycle 12,.insert 1 .negative,.cycle 3,.cycle 13,.insert 2 .negative,.cycle
     4,.cycle 14,.cycle 13,.cancel 0 0,.cycle 2,.cycle 13,.insert 0 .negative,.cycle 4,.cycle
     14,.insert 1 .negative,.cycle 5,.cycle 15,.insert 2 .negative,.cycle 6,.cycle 12,.cancel 0
     0,.cycle 7,.cycle 12,.insert 0 .negative,.cycle 9,.cycle 13,.insert 1 .negative,.cycle 10,.cycle
     14,.insert 2 .negative,.cycle 11,.cycle 9,.braid 0 0 0,.cycle 16,.cycle 11,.cancel 0 0,.cycle
     12,.cycle 10,.cancel 0 0,.cycle 11,.cycle 10,.insert 1 .negative,.cycle 13,.cycle 11,.insert 2
     .negative,.cycle 14,.cycle 8,.exposeCycle 1,.cycle 24,.cycle 17,.cycle 9,.braid 0 0 0,.cycle
     16,.cycle 7,.exposeCycle 1,.cycle 24,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 17,.cycle
     6,.exposeCycle 1,.cycle 24,.cycle 19,.cycle 7,.braid 0 0 0,.cycle 18,.cycle 5,.exposeCycle
     1,.cycle 24,.cycle 20,.cycle 6,.braid 0 0 0,.cycle 19,.cycle 4,.braid 0 0 0,.cycle 21,.cycle
     6,.exposeCycle 1,.cycle 24,.cycle 19,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.cycle 4,.braid
     0 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 21,.cycle 1,.cancel 0 0,.cycle 20,.cancel 0 0,
     .cycle 2,.insert 1 .negative,.cycle 19, .cycle 3,.cancel 0 0, .cycle 11,.cycle 1,.braid 0 0
     0,.cycle 18,.exposeCycle 1,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.cycle 1,.braid
     0 0 0,.cycle 18,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 5,.cancel 0 0,.cycle 12,.cycle 4,.cancel
     0 0,.cycle 11,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.braid 0 0 0, .cycle 10,.cycle
     1,.braid 0 0 0,.cycle 14,.exposeCycle 1,.cycle 14,.cycle 3,.exposeCycle 1,.cycle 14,.cycle
     12,.cycle 1,.braid 0 0 0,.cycle 14,.cycle 3,.braid 0 0 0,.cycle 12,.cycle 5,.cancel 0 0,.cycle
     8,.cycle 4,.cancel 0 0,.cycle 7,.cycle 2,.exposeCycle 1,.cycle 10,.cycle 9,.braid 0 0 0]]),
   ([p 0,p 1,m 0,p 1,p 1,p 1,m 0,m 2,m 1,p 0,m 1,m 1,p 2],
    [.fixed 3 [.braid 0 0 0], .exchange 7 12 false, .fixed 3 [.cycle 11, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 10, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,m 1,p 0,m 1,m 1,m 1,m 0,p 2,p 1,m 0,p 1,p 1,m 2],
    [.fixed 3 [.cycle 9,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle
     2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16, .cycle
     1,.cancel 0 0, .cycle 6,.cycle 2,.insert 2 .negative,.cycle 15, .cycle 3,.cycle 4,.insert 2
     .negative,.cycle 15, .cycle 5,.cycle 4,.insert 2 .negative,.cycle 17, .cycle 5,.cancel 0 0,
     .cycle 19,.insert 2 .positive,.cycle 2,.cycle 20,.insert 1 .positive,.cycle 3,.cycle 21,.insert
     0 .positive,.cycle 4,.cycle 22,.cycle 21,.cancel 0 0,.cycle 2,.cycle 20,.cancel 0 0,.cycle
     1,.cycle 16,.cancel 0 0,.cycle 3,.cycle 15,.cancel 0 0,.cycle 2,.cycle 11,.cancel 0 0,.cycle
     4,.cycle 13,.insert 1 .positive,.cycle 4,.cycle 11,.braid 0 0 0,.cycle 6,.cycle 8,.exposeCycle
     1,.cycle 16,.cycle 9,.cycle 9,.braid 0 0 0,.cycle 8,.cycle 7,.braid 0 0 0,.cycle 10,.cycle
     9,.exposeCycle 1,.cycle 16,.cycle 8,.cycle 6,.braid 0 0 0,.cycle 11,.cycle 8,.exposeCycle
     1,.cycle 16,.cycle 9,.cycle 5,.braid 0 0 0,.cycle 12,.cycle 7,.exposeCycle 1,.cycle 16,.cycle
     10,.cycle 4,.exposeCycle 1,.cycle 16,.cycle 13,.cycle 5,.braid 0 0 0,.cycle 12,.cycle 3,.braid 0
     0 0,.cycle 14,.cycle 5,.exposeCycle 1,.cycle 16,.cycle 12,.cycle 2,.cancel 0 0,.cycle 13,.cycle
     1,.cancel 0 0,.cycle 12,.cancel 0 0, .cycle 2], .flype 0 3 9 false, .fixed 3 [.cycle 11, .cycle
     11,.insert 0 .negative,.cycle 2,.cycle 12,.insert 1 .negative,.cycle 3,.cycle 13,.insert 2
     .negative,.cycle 4,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4,.cycle 15,.exposeCycle 1,.cycle
     16,.cycle 2,.cycle 12,.exposeCycle 1,.cycle 16,.cycle 5,.cycle 13,.braid 0 0 0,.cycle 4,.cycle
     11,.exposeCycle 1,.cycle 16,.cycle 6,.cycle 12,.braid 0 0 0,.cycle 5,.cycle 10,.exposeCycle
     1,.cycle 16,.cycle 7,.cycle 11,.braid 0 0 0,.cycle 6,.cycle 9,.cancel 0 0,.cycle 6,.cycle
     9,.insert 0 .negative,.cycle 8,.cycle 10,.insert 1 .negative,.cycle 9,.cycle 11,.insert 2
     .negative,.cycle 10,.cycle 8,.cancel 0 0,.cycle 11,.cycle 8,.insert 0 .negative,.cycle 13,.cycle
     9,.insert 1 .negative,.cycle 14,.cycle 10,.insert 2 .negative,.cycle 15,.cycle 5,.braid 0 0
     0,.cycle 20,.cycle 7,.cancel 0 0,.cycle 16,.cycle 6,.cancel 0 0,.cycle 15,.cycle 6,.insert 1
     .negative,.cycle 17,.cycle 7,.insert 2 .negative,.cycle 18,.cycle 4,.braid 0 0 0,.cycle
     21,.cycle 6,.exposeCycle 1,.cycle 24,.cycle 19,.cycle 3,.exposeCycle 1,.cycle 24,.cycle
     22,.cycle 4,.braid 0 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 21,.cycle 1,.cancel 0 0,.cycle
     20,.cancel 0 0, .cycle 18,.insert 1 .negative, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle
     17, .cycle 19,.insert 2 .positive,.cycle 2,.cycle 20,.insert 1 .positive,.cycle 3,.cycle
     21,.insert 0 .positive,.cycle 4,.cycle 22,.cycle 21,.braid 0 0 0,.cycle 4,.cycle 23,.exposeCycle
     1,.cycle 24,.cycle 2,.cycle 20,.braid 0 0 0,.cycle 5,.cycle 22,.exposeCycle 1,.cycle 24,.cycle
     3,.cycle 19,.braid 0 0 0,.cycle 6,.cycle 21,.exposeCycle 1,.cycle 24,.cycle 4,.cycle 18,.braid 0
     0 0,.cycle 7,.cycle 20,.exposeCycle 1,.cycle 24,.cycle 5,.cycle 17,.cancel 0 0,.cycle 6,.cycle
     16,.cancel 0 0,.cycle 5,.cycle 12,.cancel 0 0,.cycle 7,.cycle 11,.cancel 0 0,.cycle 6,.cycle
     7,.cancel 0 0,.cycle 8,.cycle 9,.insert 1 .positive,.cycle 8,.cycle 7,.braid 0 0 0,.cycle
     10,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 6,.exposeCycle 1,.cycle 16,.cycle 11,.cycle
     3,.exposeCycle 1,.cycle 16,.cycle 14,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle
     13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0, .cycle 7], .flype 0 4 5 false, .fixed 3 [.cycle
     11, .cycle 11,.insert 0 .negative,.cycle 2,.cycle 12,.insert 1 .negative,.cycle 3,.cycle
     13,.insert 2 .negative,.cycle 4,.cycle 14,.cycle 13,.cancel 0 0,.cycle 2,.cycle 13,.insert 0
     .negative,.cycle 4,.cycle 14,.insert 1 .negative,.cycle 5,.cycle 15,.insert 2 .negative,.cycle
     6,.cycle 12,.cancel 0 0,.cycle 7,.cycle 12,.insert 0 .negative,.cycle 9,.cycle 13,.insert 1
     .negative,.cycle 10,.cycle 14,.insert 2 .negative,.cycle 11,.cycle 9,.braid 0 0 0,.cycle
     16,.cycle 11,.cancel 0 0,.cycle 12,.cycle 10,.cancel 0 0,.cycle 11,.cycle 10,.insert 1
     .negative,.cycle 13,.cycle 11,.insert 2 .negative,.cycle 14,.cycle 8,.exposeCycle 1,.cycle
     24,.cycle 17,.cycle 9,.braid 0 0 0,.cycle 16,.cycle 7,.exposeCycle 1,.cycle 24,.cycle 18,.cycle
     8,.braid 0 0 0,.cycle 17,.cycle 6,.exposeCycle 1,.cycle 24,.cycle 19,.cycle 7,.braid 0 0
     0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 24,.cycle 20,.cycle 6,.braid 0 0 0,.cycle 19,.cycle
     4,.braid 0 0 0,.cycle 21,.cycle 6,.exposeCycle 1,.cycle 24,.cycle 19,.cycle 3,.exposeCycle
     1,.cycle 24,.cycle 22,.cycle 4,.braid 0 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 21,.cycle
     1,.cancel 0 0,.cycle 20,.cancel 0 0, .cycle 2,.insert 1 .negative,.cycle 19, .cycle 3,.cancel 0
     0, .cycle 11,.cycle 1,.braid 0 0 0,.cycle 18,.exposeCycle 1,.cycle 18,.cycle 3,.exposeCycle
     1,.cycle 18,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18,.cycle 3,.braid 0 0 0,.cycle 16,.cycle
     5,.cancel 0 0,.cycle 12,.cycle 4,.cancel 0 0,.cycle 11,.cycle 2,.exposeCycle 1,.cycle 14,.cycle
     13,.braid 0 0 0, .cycle 10,.cycle 1,.braid 0 0 0,.cycle 14,.exposeCycle 1,.cycle 14,.cycle
     3,.exposeCycle 1,.cycle 14,.cycle 12,.cycle 1,.braid 0 0 0,.cycle 14,.cycle 3,.braid 0 0
     0,.cycle 12,.cycle 5,.cancel 0 0,.cycle 8,.cycle 4,.cancel 0 0,.cycle 7,.cycle 2,.exposeCycle
     1,.cycle 10,.cycle 9,.braid 0 0 0]]),
   ([p 0,p 1,m 0,p 1,p 1,p 1,m 0,p 2,m 1,p 0,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .braid 0 0
     1, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 1,m 0,m 2,m 1,m 1,m 1,p 0,m 1,p 2,m 1],
    [.fixed 3 [.cycle 4,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cycle
     2,.insert 0 .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 1,.cycle 2,.insert 2
     .negative,.cycle 17, .cycle 3,.exposeCycle 1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle 18,
     .cycle 1,.cycle 2,.insert 2 .negative,.cycle 19, .cycle 3,.cycle 2,.insert 2 .negative,.cycle
     21, .cycle 3,.cancel 0 0, .cycle 15,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 18,.cycle
     16,.braid 0 0 0,.cycle 5,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1], .flype 0 2 14 false, .fixed 3
     [.cycle 18,.cycle 15,.insert 1 .positive,.cycle 6,.braid 0 0 0,.cycle 13,.braid 0 0 0,.cycle
     8,.cycle 16,.braid 0 0 0,.cycle 5, .cycle 16,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle
     3,.insert 1 .negative,.cycle 20,.cycle 4,.insert 2 .negative,.cycle 21, .cycle 5,.cycle
     2,.exposeCycle 1,.cycle 24,.cycle 23,.cycle 3,.insert 1 .negative,.cycle 24,.cycle 4,.insert 2
     .negative,.cycle 25, .cycle 5,.cycle 2,.cancel 0 0,.cycle 25,.cycle 1,.cancel 0 0,.cycle
     24,.cancel 0 0, .cycle 9,.braid 0 0 0, .cycle 23,.insert 0 .negative,.cycle 2,.cycle 24,.insert
     1 .negative,.cycle 3,.cycle 25,.insert 2 .negative,.cycle 4,.cycle 26,.cycle 23,.braid 0 0
     0,.cycle 6,.cycle 25,.cancel 0 0,.cycle 2,.cycle 25,.insert 2 .negative,.cycle 4,.cycle
     20,.braid 0 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 5,.cycle 22,.insert 2 .negative,.cycle
     7,.cycle 17,.braid 0 0 0,.cycle 12,.cycle 19,.cancel 0 0,.cycle 8,.cycle 19,.insert 2
     .negative,.cycle 10,.cycle 13,.braid 0 0 0,.cycle 16,.cycle 12,.exposeCycle 1,.cycle 28,.cycle
     17,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 16,.cycle
     16,.cancel 0 0,.cycle 11,.cycle 15,.cancel 0 0,.cycle 10,.cycle 14,.cancel 0 0,.cycle 9,.cycle
     14,.insert 2 .negative,.cycle 11,.cycle 8,.braid 0 0 0,.cycle 17,.cycle 7,.exposeCycle 1,.cycle
     24,.cycle 18,.cycle 10,.exposeCycle 1,.cycle 24,.cycle 15,.cycle 8,.braid 0 0 0,.cycle 17,.cycle
     11,.cancel 0 0,.cycle 12,.cycle 10,.cancel 0 0,.cycle 11,.cycle 9,.cancel 0 0,.cycle 10,.cycle
     9,.insert 2 .negative,.cycle 12,.cycle 6,.exposeCycle 1,.cycle 20,.cycle 15,.cycle 7,.braid 0 0
     0,.cycle 14,.cycle 5,.exposeCycle 1,.cycle 20,.cycle 16,.cycle 6,.braid 0 0 0,.cycle 15,.cycle
     4,.braid 0 0 0,.cycle 17,.cycle 6,.exposeCycle 1,.cycle 20,.cycle 15,.cycle 3,.exposeCycle
     1,.cycle 20,.cycle 18,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 17,.cycle
     1,.cancel 0 0,.cycle 16,.cancel 0 0,.cycle 2], .trim 14 true, .fixed 2 [.cycle 1,.cycle
     12,.cancel 0 0,.cycle 12,.insert 1 .positive,.cycle 2,.cycle 13,.insert 0 .positive,.cycle
     3,.cycle 14,.cycle 13,.cancel 0 0,.cycle 1,.cycle 12,.cancel 0 0,.cycle 12,.insert 0
     .positive,.cycle 2,.cycle 10,.cancel 0 0,.cycle 2,.cycle 9,.cancel 0 0,.cycle 1,.cycle 9,.insert
     0 .positive,.cycle 3,.cycle 7,.cancel 0 0,.cycle 3,.cycle 6,.cancel 0 0,.cycle 2,.cycle
     6,.insert 0 .positive,.cycle 4,.cycle 7,.insert 1 .positive,.cycle 5,.cycle 5,.braid 0 0
     0,.cycle 7,.cycle 6,.insert 1 .positive,.cycle 8,.cycle 4,.braid 0 0 0,.cycle 10,.cycle 2,.braid
     0 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings472_3_checked : checkShorteningTable shortenings472_3 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
