import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_15 : ShorteningTable 3 :=
  [([p 0,p 0,p 1,p 1,p 1,m 0,p 2,m 1,m 1,m 1,m 1,m 2,m 2],
    [.fixed 3 [.cycle 6,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cycle 2,.insert
     2 .negative,.cycle 19, .cycle 3,.cancel 0 0], .flype 1 2 5 true, .fixed 3 [.cycle 2,.insert 0
     .positive,.cycle 19,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 21,.braid 0 0 0,
     .cycle 3,.cycle 2,.insert 0 .positive,.cycle 23,.braid 0 0 0, .cycle 3,.cancel 0 0, .exposeCycle
     1,.cycle 22,.cycle 1,.insert 1 .negative,.cycle 24,.cycle 2,.insert 2 .negative,.cycle 25,
     .cycle 27,.insert 2 .positive,.cycle 2,.cycle 28,.insert 1 .positive,.cycle 3,.cycle 29,.insert
     0 .positive,.cycle 4,.cycle 30,.cycle 29,.braid 0 0 0,.cycle 4,.cycle 28,.exposeCycle 1,.cycle
     32,.cycle 5,.cycle 31,.exposeCycle 1,.cycle 32,.cycle 2,.cycle 29,.braid 0 0 0,.cycle 4,.cycle
     27,.braid 0 0 0,.cycle 6,.cycle 29,.exposeCycle 1,.cycle 32,.cycle 4,.cycle 26,.braid 0 0
     0,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 28,.exposeCycle 1,.cycle 32,.cycle
     5,.cycle 26,.braid 0 0 0,.cycle 7,.cycle 24,.braid 0 0 0,.cycle 9,.cycle 26,.exposeCycle
     1,.cycle 32,.cycle 7,.cycle 23,.braid 0 0 0,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 32,.cycle
     11,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 23,.braid 0 0 0,.cycle 10,.cycle 21,.braid
     0 0 0,.cycle 12,.cycle 23,.exposeCycle 1,.cycle 32,.cycle 10,.cycle 20,.cancel 0 0,.cycle
     11,.cycle 22,.insert 2 .positive,.cycle 11,.cycle 23,.insert 1 .positive,.cycle 12,.cycle
     24,.insert 0 .positive,.cycle 13,.cycle 21,.exposeCycle 1,.cycle 36,.cycle 16,.cycle 22,.braid 0
     0 0,.cycle 15,.cycle 20,.braid 0 0 0,.cycle 17,.cycle 22,.exposeCycle 1,.cycle 36,.cycle
     15,.cycle 19,.cancel 0 0,.cycle 16,.cycle 18,.cancel 0 0,.cycle 15,.cycle 19,.insert 1
     .positive,.cycle 16,.cycle 20,.insert 0 .positive,.cycle 17,.cycle 18,.braid 0 0 0,.cycle
     19,.cycle 16,.cancel 0 0,.cycle 19,.cycle 15,.cancel 0 0,.cycle 18,.cycle 16,.insert 1
     .positive,.cycle 19,.cycle 17,.insert 0 .positive,.cycle 20,.cycle 15,.braid 0 0 0,.cycle
     22,.cycle 13,.cancel 0 0,.cycle 22,.cycle 12,.cancel 0 0,.cycle 21,.cycle 13,.insert 1
     .positive,.cycle 22,.cycle 14,.insert 0 .positive,.cycle 23,.cycle 12,.braid 0 0 0,.cycle
     25,.cycle 10,.cancel 0 0,.cycle 25,.cycle 9,.cancel 0 0,.cycle 24,.cycle 5,.cancel 0 0,.cycle
     26,.cycle 4,.cancel 0 0,.cycle 25,.cycle 5,.insert 1 .positive,.cycle 26,.cycle 6,.insert 0
     .positive,.cycle 27,.cycle 4,.braid 0 0 0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 29,.cycle
     1,.cancel 0 0,.cycle 28,.cancel 0 0,.cycle 27,.insert 2 .positive,.cycle 2,.cycle 28,.insert 1
     .positive,.cycle 3,.cycle 29,.insert 0 .positive,.cycle 4,.cycle 30,.cycle 29,.cancel 0 0,.cycle
     2,.cycle 31,.insert 1 .positive,.cycle 2,.cycle 29,.braid 0 0 0,.cycle 4,.cycle 26,.cancel 0
     0,.cycle 5,.cycle 28,.insert 1 .positive,.cycle 5,.cycle 26,.braid 0 0 0,.cycle 7,.cycle
     23,.cancel 0 0,.cycle 8,.cycle 25,.insert 1 .positive,.cycle 8,.cycle 23,.braid 0 0 0,.cycle
     10,.cycle 20,.cancel 0 0,.cycle 11,.cycle 19,.cancel 0 0,.cycle 10,.cycle 18,.cancel 0 0,.cycle
     9,.cycle 18,.insert 0 .positive,.cycle 11,.cycle 15,.braid 0 0 0,.cycle 14,.cycle
     14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 28,.cycle 12,.cycle
     15,.braid 0 0 0,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 16,.cycle 15,.exposeCycle 1,.cycle
     28,.cycle 14,.cycle 12,.braid 0 0 0,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 28,.cycle
     18,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 12,.braid 0 0 0,.cycle 17,.cycle
     10,.braid 0 0 0,.cycle 19,.cycle 12,.exposeCycle 1,.cycle 28,.cycle 17,.cycle 9,.braid 0 0
     0,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 28,.cycle 21,.cycle 11,.exposeCycle 1,.cycle
     28,.cycle 18,.cycle 9,.braid 0 0 0,.cycle 20,.cycle 7,.braid 0 0 0,.cycle 22,.cycle
     9,.exposeCycle 1,.cycle 28,.cycle 20,.cycle 6,.exposeCycle 1,.cycle 28,.cycle 23,.cycle 7,.braid
     0 0 0,.cycle 22,.cycle 5,.braid 0 0 0,.cycle 24,.cycle 4,.exposeCycle 1,.cycle 28,.cycle
     25,.cycle 7,.exposeCycle 1,.cycle 28,.cycle 22,.cycle 5,.braid 0 0 0,.cycle 24,.cycle 3,.braid 0
     0 0,.cycle 26,.cycle 5,.exposeCycle 1,.cycle 28,.cycle 24,.cycle 2,.cancel 0 0,.cycle 25,.cycle
     1,.cancel 0 0,.cycle 24,.cancel 0 0, .cycle 4,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle
     20,.cycle 6,.braid 0 0 0,.cycle 17,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 2,.cancel 0 0,.cycle
     19,.cycle 3,.cancel 0 0,.cycle 16,.cycle 1], .flype 0 3 15 false, .fixed 3 [.cycle 18,.cycle
     15,.insert 1 .positive,.cycle 6,.cycle 18,.insert 1 .positive,.cycle 5,.braid 0 0 0,.cycle
     13,.braid 0 0 0,.cycle 10,.cycle 16,.braid 0 0 0,.cycle 7,.cycle 19,.braid 0 0 0,.cycle 4,
     .cycle 23,.insert 0 .negative,.cycle 2,.cycle 24,.insert 1 .negative,.cycle 3,.cycle 25,.insert
     2 .negative,.cycle 4,.cycle 26,.cycle 25,.braid 0 0 0,.cycle 4,.cycle 27,.exposeCycle 1,.cycle
     28,.cycle 2,.cycle 24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle 25,.braid 0 0 0,.cycle 4,.cycle
     23,.braid 0 0 0,.cycle 6,.cycle 25,.exposeCycle 1,.cycle 28,.cycle 4,.cycle 22,.exposeCycle
     1,.cycle 28,.cycle 7,.cycle 23,.braid 0 0 0,.cycle 6,.cycle 21,.exposeCycle 1,.cycle 28,.cycle
     8,.cycle 22,.braid 0 0 0,.cycle 7,.cycle 20,.braid 0 0 0,.cycle 9,.cycle 22,.exposeCycle
     1,.cycle 28,.cycle 7,.cycle 19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle 20,.braid 0 0 0,.cycle
     9,.cycle 18,.exposeCycle 1,.cycle 28,.cycle 11,.cycle 19,.braid 0 0 0,.cycle 10,.cycle 17,.braid
     0 0 0,.cycle 12,.cycle 19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle 16,.exposeCycle 1,.cycle
     28,.cycle 13,.cycle 17,.braid 0 0 0,.cycle 12,.cycle 13,.braid 0 0 0,.cycle 16,.cycle 15,.cancel
     0 0,.cycle 12,.cycle 14,.cancel 0 0,.cycle 11,.cycle 14,.insert 1 .negative,.cycle 13,.cycle
     15,.insert 2 .negative,.cycle 14,.cycle 10,.braid 0 0 0,.cycle 19,.cycle 12,.cancel 0 0,.cycle
     15,.cycle 11,.cancel 0 0,.cycle 14,.cycle 11,.insert 1 .negative,.cycle 16,.cycle 12,.insert 2
     .negative,.cycle 17,.cycle 7,.braid 0 0 0,.cycle 22,.cycle 9,.cancel 0 0,.cycle 18,.cycle
     8,.cancel 0 0,.cycle 17,.cycle 8,.insert 1 .negative,.cycle 19,.cycle 9,.insert 2
     .negative,.cycle 20,.cycle 7,.insert 1 .negative,.cycle 24,.cycle 8,.insert 2 .negative,.cycle
     25,.cycle 5,.exposeCycle 1,.cycle 32,.cycle 28,.cycle 6,.braid 0 0 0,.cycle 27,.cycle 4,.braid 0
     0 0,.cycle 29,.cycle 6,.exposeCycle 1,.cycle 32,.cycle 27,.cycle 3,.exposeCycle 1,.cycle
     32,.cycle 30,.cycle 4,.braid 0 0 0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0
     0,.cycle 28,.cancel 0 0,.cycle 27,.insert 0 .negative,.cycle 2,.cycle 28,.insert 1
     .negative,.cycle 3,.cycle 29,.insert 2 .negative,.cycle 4,.cycle 30,.cycle 29,.cancel 0 0,.cycle
     2,.cycle 29,.insert 0 .negative,.cycle 4,.cycle 30,.insert 1 .negative,.cycle 5,.cycle
     31,.insert 2 .negative,.cycle 6,.cycle 26,.braid 0 0 0,.cycle 11,.cycle 28,.cancel 0 0,.cycle
     7,.cycle 28,.insert 2 .negative,.cycle 9,.cycle 23,.braid 0 0 0,.cycle 14,.cycle 25,.cancel 0
     0,.cycle 10,.cycle 25,.insert 2 .negative,.cycle 12,.cycle 20,.braid 0 0 0,.cycle 17,.cycle
     22,.cancel 0 0,.cycle 13,.cycle 22,.insert 2 .negative,.cycle 15,.cycle 19,.exposeCycle 1,.cycle
     36,.cycle 18,.cycle 20,.braid 0 0 0,.cycle 17,.cycle 18,.braid 0 0 0,.cycle 19,.cycle
     20,.exposeCycle 1,.cycle 36,.cycle 17,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
     18,.braid 0 0 0,.cycle 19,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 17,.braid 0 0
     0,.cycle 20,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
     14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 13,.exposeCycle
     1,.cycle 36,.cycle 24,.cycle 14,.braid 0 0 0,.cycle 23,.cycle 12,.braid 0 0 0,.cycle 25,.cycle
     14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle
     12,.braid 0 0 0,.cycle 25,.cycle 7,.braid 0 0 0,.cycle 30,.cycle 6,.exposeCycle 1,.cycle
     36,.cycle 31,.cycle 9,.exposeCycle 1,.cycle 36,.cycle 28,.cycle 7,.braid 0 0 0,.cycle 30,.cycle
     10,.cancel 0 0,.cycle 25,.cycle 9,.cancel 0 0,.cycle 24,.cycle 3,.braid 0 0 0,.cycle 30,.cycle
     5,.cancel 0 0,.cycle 26,.cycle 5,.insert 2 .negative,.cycle 28,.cycle 2,.cancel 0 0,.cycle
     29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0 0, .cycle 22,.cycle 1,.braid 0 0 0,.cycle 26,.cycle
     4,.cancel 0 0,.cycle 21,.exposeCycle 1,.cycle 24, .cycle 1,.cycle 1,.braid 0 0 0,.cycle
     24,.exposeCycle 1,.cycle 24,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.cycle 1,.braid 0 0
     0,.cycle 24,.cycle 5,.insert 1 .positive,.cycle 22,.cycle 3,.braid 0 0 0,.cycle 24,.cycle
     2,.exposeCycle 1,.cycle 26,.cycle 25,.braid 0 0 0, .cycle 27,.insert 2 .positive,.cycle 2,.cycle
     28,.insert 1 .positive,.cycle 3,.cycle 29,.insert 0 .positive,.cycle 4,.cycle 30,.cycle
     29,.exposeCycle 1,.cycle 32,.cycle 4,.cycle 30,.braid 0 0 0,.cycle 3,.cycle 28,.cancel 0
     0,.cycle 3,.cycle 27,.cancel 0 0,.cycle 2,.cycle 28,.insert 1 .positive,.cycle 3,.cycle
     29,.insert 0 .positive,.cycle 4,.cycle 27,.braid 0 0 0,.cycle 6,.cycle 25,.cancel 0 0,.cycle
     6,.cycle 24,.cancel 0 0,.cycle 5,.cycle 25,.insert 1 .positive,.cycle 6,.cycle 26,.insert 0
     .positive,.cycle 7,.cycle 24,.braid 0 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 9,.cycle
     21,.cancel 0 0,.cycle 8,.cycle 22,.insert 1 .positive,.cycle 9,.cycle 23,.insert 0
     .positive,.cycle 10,.cycle 21,.braid 0 0 0,.cycle 12,.cycle 19,.braid 0 0 0,.cycle 14,.cycle
     18,.exposeCycle 1,.cycle 32,.cycle 15,.cycle 21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle
     19,.braid 0 0 0,.cycle 14,.cycle 17,.braid 0 0 0,.cycle 16,.cycle 19,.exposeCycle 1,.cycle
     32,.cycle 14,.cycle 16,.braid 0 0 0,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 32,.cycle
     18,.cycle 18,.exposeCycle 1,.cycle 32,.cycle 15,.cycle 16,.braid 0 0 0,.cycle 17,.cycle
     14,.braid 0 0 0,.cycle 19,.cycle 16,.exposeCycle 1,.cycle 32,.cycle 17,.cycle 13,.braid 0 0
     0,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 32,.cycle 21,.cycle 15,.exposeCycle 1,.cycle
     32,.cycle 18,.cycle 13,.braid 0 0 0,.cycle 20,.cycle 11,.braid 0 0 0,.cycle 22,.cycle
     13,.exposeCycle 1,.cycle 32,.cycle 20,.cycle 10,.cancel 0 0,.cycle 21,.cycle 9,.cancel 0
     0,.cycle 20,.cycle 5,.braid 0 0 0,.cycle 24,.cycle 4,.exposeCycle 1,.cycle 28,.cycle 25,.cycle
     7,.exposeCycle 1,.cycle 28,.cycle 22,.cycle 5,.braid 0 0 0,.cycle 24,.cycle 3,.braid 0 0
     0,.cycle 26,.cycle 5,.exposeCycle 1,.cycle 28,.cycle 24,.cycle 2,.cancel 0 0,.cycle 25,.cycle
     1,.cancel 0 0,.cycle 24,.cancel 0 0, .cycle 4,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle
     20,.cycle 6,.braid 0 0 0,.cycle 17,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 2,.cancel 0 0,.cycle
     19,.cycle 3,.cancel 0 0,.cycle 16,.cycle 1], .flype 0 3 15 false, .fixed 3 [.cycle 18,.cycle
     15,.insert 1 .positive,.cycle 6,.cycle 18,.insert 1 .positive,.cycle 5,.braid 0 0 0,.cycle
     13,.braid 0 0 0,.cycle 10,.cycle 16,.braid 0 0 0,.cycle 7,.cycle 19,.braid 0 0 0,.cycle 4,
     .cycle 23,.insert 0 .negative,.cycle 2,.cycle 24,.insert 1 .negative,.cycle 3,.cycle 25,.insert
     2 .negative,.cycle 4,.cycle 26,.cycle 25,.cancel 0 0,.cycle 2,.cycle 25,.insert 0
     .negative,.cycle 4,.cycle 26,.insert 1 .negative,.cycle 5,.cycle 27,.insert 2 .negative,.cycle
     6,.cycle 24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle 25,.braid 0 0 0,.cycle 8,.cycle 23,.braid 0
     0 0,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 22,.exposeCycle 1,.cycle
     32,.cycle 11,.cycle 23,.braid 0 0 0,.cycle 10,.cycle 21,.exposeCycle 1,.cycle 32,.cycle
     12,.cycle 22,.braid 0 0 0,.cycle 11,.cycle 20,.braid 0 0 0,.cycle 13,.cycle 22,.exposeCycle
     1,.cycle 32,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle 20,.braid 0 0 0,.cycle
     13,.cycle 18,.exposeCycle 1,.cycle 32,.cycle 15,.cycle 19,.braid 0 0 0,.cycle 14,.cycle
     17,.braid 0 0 0,.cycle 16,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle 16,.exposeCycle
     1,.cycle 32,.cycle 17,.cycle 17,.braid 0 0 0,.cycle 16,.cycle 15,.braid 0 0 0,.cycle 18,.cycle
     17,.exposeCycle 1,.cycle 32,.cycle 16,.cycle 12,.braid 0 0 0,.cycle 21,.cycle 14,.cancel 0
     0,.cycle 17,.cycle 14,.insert 2 .negative,.cycle 19,.cycle 9,.braid 0 0 0,.cycle 24,.cycle
     11,.cancel 0 0,.cycle 20,.cycle 11,.insert 2 .negative,.cycle 22,.cycle 6,.braid 0 0 0,.cycle
     27,.cycle 8,.cancel 0 0,.cycle 23,.cycle 8,.insert 2 .negative,.cycle 25,.cycle 5,.exposeCycle
     1,.cycle 32,.cycle 28,.cycle 6,.braid 0 0 0,.cycle 27,.cycle 4,.braid 0 0 0,.cycle 29,.cycle
     6,.exposeCycle 1,.cycle 32,.cycle 27,.cycle 3,.exposeCycle 1,.cycle 32,.cycle 30,.cycle 4,.braid
     0 0 0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0 0,
     .cycle 19,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 26,.cycle 25,.cycle 3,.braid 0 0 0,.cycle
     24,.cycle 1,.braid 0 0 0,.cycle 26,.cycle 3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle 5,.cancel
     0 0,.cycle 20,.cycle 4,.cancel 0 0,.cycle 19,.exposeCycle 1,.cycle 22,.cycle 1,.braid 0 0
     0,.cycle 22, .cycle 1,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0,
     .cycle 9,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 1,.cycle 2,.insert 1 .positive,.cycle
     15,.braid 0 0 0, .cycle 4,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 6,.braid 0 0
     0,.cycle 11,.cycle 13,.braid 0 0 0,.cycle 4,.cycle 2,.cancel 0 0,.cycle 13,.cycle 3,.cancel 0
     0,.cycle 10,.cycle 1], .flype 0 3 9 false, .fixed 3 [.cycle 12,.cycle 9,.insert 1
     .positive,.cycle 6,.cycle 12,.insert 1 .positive,.cycle 5,.braid 0 0 0,.cycle 7,.braid 0 0
     0,.cycle 10,.cycle 10,.braid 0 0 0,.cycle 7,.cycle 13,.braid 0 0 0,.cycle 4, .cycle 13,.braid 0
     0 0,.cycle 2,.cancel 0 0,.cycle 13,.insert 2 .negative, .cycle 1,.cycle 2,.cancel 0 0,.cycle
     13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0]]),
   ([p 0,p 1,m 0,p 2,p 1,m 0,p 1,p 1,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,m 1,m 0,p 2,p 1,m 0,p 1,p 1,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 1,m 0,p 2,p 1,m 0,p 1,p 1,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,m 1,m 0,p 2,p 1,m 0,p 1,p 1,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 1,m 0,p 1,m 2,m 1,m 1,p 2,p 2,m 1,m 1],
    [.flype 9 2 10 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,p 1,p 0,m 2,m 1,m 1,m 1,m 1,p 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 1,m 0,p 2,p 2,m 1,m 1,m 1,m 1,m 2,m 1],
    [.flype 0 2 4 true, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel
     0 0]]),
   ([p 0,p 0,m 1,m 2,p 1,m 0,p 1,p 2,m 1,m 1,m 1,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,m 0,p 1,m 2,m 1,m 1,m 1,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,m 1,p 0,m 1,m 2,p 1,p 1,p 1,p 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 2,m 1,p 0,m 1,p 2,p 1,p 1,p 1,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 2,p 1,m 0,p 1,p 2,m 1,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_15_checked : checkDetectionReplayTable shortenings373_15 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
