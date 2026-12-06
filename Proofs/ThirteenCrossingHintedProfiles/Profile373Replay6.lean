import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_6 : ShorteningTable 3 :=
  [([p 0,m 1,p 0,m 2,p 1,p 1,p 1,m 0,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cancel 0 0,
     .cycle 3,.cycle 2,.insert 2 .positive,.cycle 17,.braid 0 0 0, .cycle 7,.braid 0 0 0,.cycle
     3,.braid 0 0 0,.cycle 16,.cycle 6,.braid 0 0 0,.cycle 13,.cycle 13,.braid 0 0 0,.cycle 6,.cycle
     2,.cancel 0 0,.cycle 15,.cycle 3,.cancel 0 0,.cycle 12,.cycle 1], .flype 0 3 9 false, .fixed 3
     [.cycle 14,.cycle 9,.insert 1 .positive,.cycle 8,.cycle 12,.insert 1 .positive,.cycle 7,.braid 0
     0 0,.cycle 7,.braid 0 0 0,.cycle 12,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 13,.braid 0 0
     0,.cycle 6, .cycle 2,.exposeCycle 1,.cycle 18,.cycle 17,.cycle 3,.insert 1 .positive,.cycle
     18,.cycle 1,.braid 0 0 0,.cycle 20,.exposeCycle 1,.cycle 20, .cycle 20,.cancel 0 0, .cycle
     3,.braid 0 0 0,.cycle 16,.cycle 2,.exposeCycle 1,.cycle 18,.cycle 17,.braid 0 0 0, .cycle
     18,.cancel 0 0, .cycle 4,.exposeCycle 1,.cycle 16,.cycle 13,.cycle 2,.braid 0 0 0,.cycle
     15,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cycle 3], .trim 18 true, .fixed 2 [.cycle
     2,.cycle 15,.cancel 0 0,.cycle 1,.cycle 14,.cancel 0 0]]),
   ([p 0,p 1,m 0,p 2,p 1,p 1,p 1,p 0,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,m 1,m 0,p 2,p 1,p 1,p 1,p 0,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 1,m 0,p 2,p 1,p 1,p 1,m 0,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,m 1,m 0,p 2,p 1,p 1,p 1,m 0,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 1,p 2,m 1,m 1,p 0,m 2,p 1,p 1,p 2,p 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,p 0,p 2,m 1,m 1,p 2,p 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 1,p 2,m 1,m 1,p 0,m 2,m 1,m 1,p 2,p 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,m 0,p 2,p 1,p 1,m 2,m 1],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 1,m 2,m 1,m 1,m 0,p 2,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 2,m 1,m 1,m 1,p 0,m 1,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 1,m 2,p 1,p 1,m 0,m 2,m 1,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3,.insert 2 .negative, .cycle 11,.exposeCycle 1,.cycle 14, .cycle
     1,.exposeCycle 1,.cycle 14, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15, .cycle 3,.cancel 0
     0, .cycle 5,.exposeCycle 1,.cycle 14, .cycle 1,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0
     0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0
     .positive,.cycle 19,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 8,.insert 2 .negative, .cycle
     20,.insert 2 .negative, .cycle 20,.braid 0 0 0, .cycle 20,.braid 0 0 0,.cycle 2,.cancel 0
     0,.cycle 19, .cycle 20,.insert 1 .negative, .cycle 23,.insert 0 .negative,.cycle 2,.cycle
     24,.insert 1 .negative,.cycle 3,.cycle 25,.insert 2 .negative,.cycle 4,.cycle 26,.cycle
     23,.braid 0 0 0,.cycle 6,.cycle 25,.cancel 0 0,.cycle 2,.cycle 25,.insert 2 .negative,.cycle
     4,.cycle 20,.braid 0 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 5,.cycle 22,.insert 2
     .negative,.cycle 7,.cycle 17,.braid 0 0 0,.cycle 12,.cycle 19,.cancel 0 0,.cycle 8,.cycle
     19,.insert 2 .negative,.cycle 10,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 17,.braid 0
     0 0,.cycle 12,.cycle 15,.braid 0 0 0,.cycle 14,.cycle 17,.exposeCycle 1,.cycle 28,.cycle
     12,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 15,.braid 0 0 0,.cycle 14,.cycle
     13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle 14,.braid 0 0 0,.cycle 15,.cycle 12,.braid 0 0
     0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 11,.exposeCycle 1,.cycle
     28,.cycle 18,.cycle 12,.braid 0 0 0,.cycle 17,.cycle 10,.exposeCycle 1,.cycle 28,.cycle
     19,.cycle 11,.braid 0 0 0,.cycle 18,.cycle 9,.braid 0 0 0,.cycle 20,.cycle 11,.exposeCycle
     1,.cycle 28,.cycle 18,.cycle 8,.exposeCycle 1,.cycle 28,.cycle 21,.cycle 9,.braid 0 0 0,.cycle
     20,.cycle 7,.exposeCycle 1,.cycle 28,.cycle 22,.cycle 8,.braid 0 0 0,.cycle 21,.cycle 4,.braid 0
     0 0,.cycle 25,.cycle 6,.cancel 0 0,.cycle 21,.cycle 5,.cancel 0 0,.cycle 20,.cycle 5,.insert 1
     .negative,.cycle 22,.cycle 6,.insert 2 .negative,.cycle 23,.cycle 3,.braid 0 0 0,.cycle
     26,.cycle 5,.exposeCycle 1,.cycle 28,.cycle 24,.cycle 2,.cancel 0 0,.cycle 25,.cycle 1,.cancel 0
     0,.cycle 24,.cancel 0 0, .cycle 14,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 20,.cycle 6,.braid
     0 0 0,.cycle 17,.cycle 10,.braid 0 0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle 19,.cycle 3,.cancel
     0 0,.cycle 16,.cycle 1], .flype 0 3 6 false, .fixed 3 [.cycle 18,.cycle 6,.insert 1
     .positive,.cycle 15,.cycle 9,.insert 1 .positive,.cycle 14,.braid 0 0 0,.cycle 4,.braid 0 0
     0,.cycle 19,.cycle 7,.braid 0 0 0,.cycle 16,.cycle 10,.braid 0 0 0,.cycle 13, .cycle 23,.insert
     2 .positive,.cycle 2,.cycle 24,.insert 1 .positive,.cycle 3,.cycle 25,.insert 0 .positive,.cycle
     4,.cycle 26,.cycle 25,.braid 0 0 0,.cycle 4,.cycle 24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle
     27,.exposeCycle 1,.cycle 28,.cycle 2,.cycle 25,.braid 0 0 0,.cycle 4,.cycle 23,.braid 0 0
     0,.cycle 6,.cycle 25,.exposeCycle 1,.cycle 28,.cycle 4,.cycle 22,.braid 0 0 0,.cycle 7,.cycle
     21,.exposeCycle 1,.cycle 28,.cycle 8,.cycle 24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle
     22,.braid 0 0 0,.cycle 7,.cycle 20,.braid 0 0 0,.cycle 9,.cycle 22,.exposeCycle 1,.cycle
     28,.cycle 7,.cycle 19,.braid 0 0 0,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 28,.cycle 11,.cycle
     21,.exposeCycle 1,.cycle 28,.cycle 8,.cycle 19,.braid 0 0 0,.cycle 10,.cycle 17,.braid 0 0
     0,.cycle 12,.cycle 19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle 16,.braid 0 0 0,.cycle 13,.cycle
     18,.exposeCycle 1,.cycle 28,.cycle 11,.cycle 15,.cancel 0 0,.cycle 12,.cycle 14,.cancel 0
     0,.cycle 11,.cycle 15,.insert 1 .positive,.cycle 12,.cycle 16,.insert 0 .positive,.cycle
     13,.cycle 14,.braid 0 0 0,.cycle 15,.cycle 12,.cancel 0 0,.cycle 15,.cycle 11,.cancel 0 0,.cycle
     14,.cycle 12,.insert 1 .positive,.cycle 15,.cycle 13,.insert 0 .positive,.cycle 16,.cycle
     11,.braid 0 0 0,.cycle 18,.cycle 9,.cancel 0 0,.cycle 18,.cycle 8,.cancel 0 0,.cycle 17,.cycle
     9,.insert 1 .positive,.cycle 18,.cycle 10,.insert 0 .positive,.cycle 19,.cycle 8,.braid 0 0
     0,.cycle 21,.cycle 6,.exposeCycle 1,.cycle 28,.cycle 23,.cycle 7,.braid 0 0 0,.cycle 22,.cycle
     5,.cancel 0 0,.cycle 22,.cycle 7,.insert 1 .positive,.cycle 22,.cycle 5,.braid 0 0 0,.cycle
     24,.cycle 2,.cancel 0 0,.cycle 25,.cycle 1,.cancel 0 0,.cycle 24,.cancel 0 0, .braid 0 0 0,
     .cycle 1,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0, .cycle
     3,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 4,.insert 1 .positive,.cycle
     15,.cycle 5,.insert 0 .positive,.cycle 16,.cycle 3,.braid 0 0 0,.cycle 18,.cycle 1,.braid 0 0
     0,.cycle 20,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.exposeCycle 1,.cycle 20,.cycle 1,.braid
     0 0 0,.cycle 20, .cycle 18,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle
     3,.braid 0 0 0,.cycle 18,.cycle 5,.cancel 0 0,.cycle 14,.cycle 1,.braid 0 0 0,.cycle 18,.cycle
     3,.exposeCycle 1,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18,
     .cycle 18,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18,.cycle 4,.insert 2
     .negative,.cycle 17, .cycle 21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle
     3,.cycle 23,.insert 0 .positive,.cycle 4,.cycle 24,.cycle 23,.cancel 0 0,.cycle 2,.cycle
     25,.insert 1 .positive,.cycle 2,.cycle 23,.braid 0 0 0,.cycle 4,.cycle 20,.cancel 0 0,.cycle
     5,.cycle 22,.insert 1 .positive,.cycle 5,.cycle 20,.braid 0 0 0,.cycle 7,.cycle 17,.cancel 0
     0,.cycle 8,.cycle 19,.insert 1 .positive,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 10,.cycle
     14,.braid 0 0 0,.cycle 13,.cycle 13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle 16,.exposeCycle
     1,.cycle 26,.cycle 11,.cycle 14,.braid 0 0 0,.cycle 13,.cycle 12,.braid 0 0 0,.cycle 15,.cycle
     14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 11,.cancel 0 0,.cycle 14,.cycle 13,.insert 2
     .positive,.cycle 14,.cycle 14,.insert 1 .positive,.cycle 15,.cycle 15,.insert 0 .positive,.cycle
     16,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.braid 0 0 0,.cycle 18,.cycle
     11,.braid 0 0 0,.cycle 20,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 10,.cancel 0
     0,.cycle 19,.cycle 9,.cancel 0 0,.cycle 18,.cycle 10,.insert 1 .positive,.cycle 19,.cycle
     11,.insert 0 .positive,.cycle 20,.cycle 9,.braid 0 0 0,.cycle 22,.cycle 7,.cancel 0 0,.cycle
     22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle
     22,.cancel 0 0,.cycle 21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle
     3,.cycle 23,.insert 0 .positive,.cycle 4,.cycle 24,.cycle 23,.braid 0 0 0,.cycle 4,.cycle
     22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle
     23,.braid 0 0 0,.cycle 4,.cycle 21,.braid 0 0 0,.cycle 6,.cycle 23,.exposeCycle 1,.cycle
     26,.cycle 4,.cycle 20,.braid 0 0 0,.cycle 7,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
     22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 20,.braid 0 0 0,.cycle 7,.cycle 18,.braid 0 0
     0,.cycle 9,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 17,.braid 0 0 0,.cycle 10,.cycle
     16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
     17,.braid 0 0 0,.cycle 10,.cycle 15,.braid 0 0 0,.cycle 12,.cycle 17,.exposeCycle 1,.cycle
     26,.cycle 10,.cycle 14,.cancel 0 0,.cycle 11,.cycle 13,.cancel 0 0,.cycle 10,.cycle 14,.insert 1
     .positive,.cycle 11,.cycle 15,.insert 0 .positive,.cycle 12,.cycle 13,.braid 0 0 0,.cycle
     14,.cycle 11,.cancel 0 0,.cycle 14,.cycle 10,.cancel 0 0,.cycle 13,.cycle 9,.cancel 0 0,.cycle
     12,.cycle 9,.insert 0 .positive,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 17,.cycle 5,.exposeCycle
     1,.cycle 22,.cycle 18,.cycle 8,.exposeCycle 1,.cycle 22,.cycle 15,.cycle 6,.braid 0 0 0,.cycle
     17,.cycle 4,.braid 0 0 0,.cycle 19,.cycle 6,.exposeCycle 1,.cycle 22,.cycle 17,.cycle
     3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle 4,.braid 0 0 0,.cycle 19,.cycle 2,.cancel 0 0,.cycle
     19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0, .cycle 8,.braid 0 0 0,.cycle 3,.braid 0 0
     0,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 11,.cycle 10,.braid 0 0 0,.cycle 7,.cycle 2,.cancel 0
     0,.cycle 13,.cycle 3,.cancel 0 0,.cycle 10,.cycle 1], .flype 0 3 6 false, .fixed 3 [.cycle
     12,.cycle 6,.insert 1 .positive,.cycle 9,.cycle 9,.insert 1 .positive,.cycle 8,.braid 0 0
     0,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 7,.braid 0 0 0,.cycle 10,.cycle 10,.braid 0 0 0,.cycle
     7, .cycle 17,.insert 0 .negative,.cycle 2,.cycle 18,.insert 1 .negative,.cycle 3,.cycle
     19,.insert 2 .negative,.cycle 4,.cycle 20,.cycle 17,.braid 0 0 0,.cycle 6,.cycle 19,.cancel 0
     0,.cycle 2,.cycle 19,.insert 2 .negative,.cycle 4,.cycle 17,.insert 1 .negative,.cycle 8,.cycle
     18,.insert 2 .negative,.cycle 9,.cycle 15,.exposeCycle 1,.cycle 26,.cycle 12,.cycle 16,.braid 0
     0 0,.cycle 11,.cycle 14,.braid 0 0 0,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 26,.cycle
     11,.cycle 13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle 14,.braid 0 0 0,.cycle 13,.cycle
     12,.exposeCycle 1,.cycle 26,.cycle 15,.cycle 13,.braid 0 0 0,.cycle 14,.cycle 11,.braid 0 0
     0,.cycle 16,.cycle 13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle 10,.exposeCycle 1,.cycle
     26,.cycle 17,.cycle 11,.braid 0 0 0,.cycle 16,.cycle 9,.exposeCycle 1,.cycle 26,.cycle 18,.cycle
     10,.braid 0 0 0,.cycle 17,.cycle 8,.braid 0 0 0,.cycle 19,.cycle 10,.exposeCycle 1,.cycle
     26,.cycle 17,.cycle 7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 8,.braid 0 0 0,.cycle 19,.cycle
     6,.braid 0 0 0,.cycle 21,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19,.cycle 5,.exposeCycle
     1,.cycle 26,.cycle 22,.cycle 6,.braid 0 0 0,.cycle 21,.cycle 4,.braid 0 0 0,.cycle 23,.cycle
     6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle 4,.braid
     0 0 0,.cycle 23,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle
     21,.insert 0 .negative,.cycle 2,.cycle 22,.insert 1 .negative,.cycle 3,.cycle 23,.insert 2
     .negative,.cycle 4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0
     0,.cycle 3,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle
     21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 17,.braid 0 0
     0,.cycle 10,.cycle 16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 19,.exposeCycle 1,.cycle
     26,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 20,.cancel 0 0,.cycle 5,.cycle 19,.cancel 0
     0,.cycle 4,.cycle 13,.braid 0 0 0,.cycle 10,.cycle 15,.cancel 0 0,.cycle 6,.cycle 14,.cancel 0
     0,.cycle 5,.cycle 14,.insert 1 .negative,.cycle 7,.cycle 15,.insert 2 .negative,.cycle 8,.cycle
     10,.braid 0 0 0,.cycle 13,.cycle 12,.cancel 0 0,.cycle 9,.cycle 11,.cancel 0 0,.cycle 8,.cycle
     11,.insert 1 .negative,.cycle 10,.cycle 12,.insert 2 .negative,.cycle 11,.cycle 7,.braid 0 0
     0,.cycle 16,.cycle 9,.cancel 0 0,.cycle 12,.cycle 8,.cancel 0 0,.cycle 11,.cycle 8,.insert 1
     .negative,.cycle 13,.cycle 9,.insert 2 .negative,.cycle 14,.cycle 6,.cancel 0 0,.cycle 15,.cycle
     6,.insert 0 .negative,.cycle 17,.cycle 7,.insert 1 .negative,.cycle 18,.cycle 8,.insert 2
     .negative,.cycle 19,.cycle 3,.braid 0 0 0,.cycle 24,.cycle 5,.cancel 0 0,.cycle 20,.cycle
     5,.insert 2 .negative,.cycle 22,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle
     22,.cancel 0 0, .cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.exposeCycle
     1,.cycle 16, .cycle 1,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 1,m 2,p 1,p 1,m 0,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cancel 0 0,
     .cycle 4,.cycle 2,.insert 2 .positive,.cycle 17,.braid 0 0 0, .cycle 6,.braid 0 0 0,.cycle
     3,.braid 0 0 0,.cycle 16,.cycle 6,.braid 0 0 0,.cycle 13,.cycle 14,.braid 0 0 0,.cycle 5,.cycle
     2,.cancel 0 0,.cycle 15,.cycle 3,.cancel 0 0,.cycle 12,.cycle 1], .flype 0 3 10 false, .fixed 3
     [.cycle 14,.cycle 10,.insert 1 .positive,.cycle 7,.cycle 13,.insert 1 .positive,.cycle 6,.braid
     0 0 0,.cycle 8,.braid 0 0 0,.cycle 11,.cycle 11,.braid 0 0 0,.cycle 8,.cycle 14,.braid 0 0
     0,.cycle 5, .cycle 2,.exposeCycle 1,.cycle 18,.cycle 17,.cycle 3,.insert 1 .positive,.cycle
     18,.cycle 1,.braid 0 0 0,.cycle 20,.exposeCycle 1,.cycle 20, .cycle 20,.cancel 0 0, .cycle
     4,.exposeCycle 1,.cycle 18,.cycle 15,.cycle 2,.braid 0 0 0,.cycle 17,.cycle 2,.insert 2
     .negative,.cycle 19, .cycle 3,.cycle 3], .trim 20 true, .fixed 2 [.cycle 2,.cycle 17,.cancel 0
     0,.cycle 1,.cycle 16,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 2,m 1,m 1,m 1,p 0,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_6_checked : checkDetectionReplayTable shortenings373_6 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
