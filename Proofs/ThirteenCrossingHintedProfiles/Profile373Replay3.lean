import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_3 : ShorteningTable 3 :=
  [([p 0,p 1,m 0,p 2,m 1,m 1,m 1,p 0,p 2,p 1,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,m 1,m 0,p 2,m 1,m 1,m 1,p 0,p 2,p 1,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 1,m 0,p 2,m 1,m 1,m 1,m 0,p 2,p 1,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,m 1,m 0,p 2,m 1,m 1,m 1,m 0,p 2,p 1,p 1,p 1,m 2],
    [.fixed 3 [.braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 1,p 0,m 2,m 1,m 1,m 1,m 0,p 2,p 1,p 1,p 1,m 2],
    [.fixed 3 [.cycle 8,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cancel 0 0,
     .cycle 7,.exposeCycle 1,.cycle 16,.cycle 4,.insert 0 .positive,.cycle 15,.cycle 3,.exposeCycle
     1,.cycle 18,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18, .cycle 5,.exposeCycle 1,.cycle 18,.cycle
     4,.insert 0 .positive,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 1,.braid 0 0
     0,.cycle 20, .cycle 5,.exposeCycle 1,.cycle 20,.cycle 4,.insert 0 .positive,.cycle 19,.cycle
     3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 22, .cycle 5,.cancel 0 0,
     .cycle 2,.insert 1 .negative,.cycle 21, .cycle 23,.insert 2 .positive,.cycle 2,.cycle 24,.insert
     1 .positive,.cycle 3,.cycle 25,.insert 0 .positive,.cycle 4,.cycle 26,.cycle 25,.cancel 0
     0,.cycle 2,.cycle 24,.cancel 0 0,.cycle 1,.cycle 20,.cancel 0 0,.cycle 3,.cycle 19,.cancel 0
     0,.cycle 2,.cycle 15,.cancel 0 0,.cycle 4,.cycle 14,.cancel 0 0,.cycle 3,.cycle 10,.braid 0 0
     0,.cycle 7,.cycle 12,.exposeCycle 1,.cycle 16,.cycle 5,.cycle 9,.braid 0 0 0,.cycle 8,.cycle
     11,.exposeCycle 1,.cycle 16,.cycle 6,.cycle 8,.braid 0 0 0,.cycle 9,.cycle 10,.exposeCycle
     1,.cycle 16,.cycle 7,.cycle 7,.cancel 0 0,.cycle 8,.cycle 9,.insert 2 .positive,.cycle 8,.cycle
     10,.insert 1 .positive,.cycle 9,.cycle 11,.insert 0 .positive,.cycle 10,.cycle 8,.exposeCycle
     1,.cycle 20,.cycle 13,.cycle 9,.braid 0 0 0,.cycle 12,.cycle 7,.braid 0 0 0,.cycle 14,.cycle
     9,.exposeCycle 1,.cycle 20,.cycle 12,.cycle 6,.braid 0 0 0,.cycle 15,.cycle 8,.exposeCycle
     1,.cycle 20,.cycle 13,.cycle 5,.braid 0 0 0,.cycle 16,.cycle 4,.exposeCycle 1,.cycle 20,.cycle
     17,.cycle 7,.exposeCycle 1,.cycle 20,.cycle 14,.cycle 5,.braid 0 0 0,.cycle 16,.cycle 3,.braid 0
     0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 20,.cycle 16,.cycle 2,.cancel 0 0,.cycle 17,.cycle
     1,.cancel 0 0,.cycle 16,.cancel 0 0,.cycle 15,.insert 2 .positive,.cycle 2,.cycle 16,.insert 1
     .positive,.cycle 3,.cycle 17,.insert 0 .positive,.cycle 4,.cycle 18,.cycle 17,.exposeCycle
     1,.cycle 20,.cycle 4,.cycle 18,.braid 0 0 0,.cycle 3,.cycle 16,.exposeCycle 1,.cycle 20,.cycle
     5,.cycle 17,.braid 0 0 0,.cycle 4,.cycle 15,.exposeCycle 1,.cycle 20,.cycle 6,.cycle 16,.braid 0
     0 0,.cycle 5,.cycle 14,.cancel 0 0,.cycle 5,.cycle 16,.insert 2 .positive,.cycle 5,.cycle
     17,.insert 1 .positive,.cycle 6,.cycle 18,.insert 0 .positive,.cycle 7,.cycle 15,.exposeCycle
     1,.cycle 24,.cycle 10,.cycle 16,.braid 0 0 0,.cycle 9,.cycle 14,.braid 0 0 0,.cycle 11,.cycle
     16,.exposeCycle 1,.cycle 24,.cycle 9,.cycle 13,.cancel 0 0,.cycle 10,.cycle 15,.insert 2
     .positive,.cycle 10,.cycle 16,.insert 1 .positive,.cycle 11,.cycle 17,.insert 0 .positive,.cycle
     12,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 15,.braid 0 0 0,.cycle 14,.cycle
     13,.braid 0 0 0,.cycle 16,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 12,.cancel 0
     0,.cycle 15,.cycle 14,.insert 2 .positive,.cycle 15,.cycle 15,.insert 1 .positive,.cycle
     16,.cycle 16,.insert 0 .positive,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 32,.cycle 20,.cycle
     14,.braid 0 0 0,.cycle 19,.cycle 12,.braid 0 0 0,.cycle 21,.cycle 14,.exposeCycle 1,.cycle
     32,.cycle 19,.cycle 11,.cancel 0 0,.cycle 20,.cycle 10,.cancel 0 0,.cycle 19,.cycle 9,.cancel 0
     0,.cycle 18,.cycle 9,.insert 0 .positive,.cycle 20,.cycle 10,.insert 2 .positive,.cycle
     21,.cycle 11,.insert 1 .positive,.cycle 22,.cycle 9,.exposeCycle 1,.cycle 32,.cycle 24,.cycle
     7,.braid 0 0 0,.cycle 26,.cycle 9,.braid 0 0 0,.cycle 24,.cycle 8,.exposeCycle 1,.cycle
     32,.cycle 25,.cycle 5,.cancel 0 0,.cycle 26,.cycle 7,.insert 1 .positive,.cycle 26,.cycle
     5,.braid 0 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0
     0, .cycle 9,.cycle 1,.braid 0 0 0,.cycle 26,.exposeCycle 1,.cycle 26,.cycle 3,.exposeCycle
     1,.cycle 26,.cycle 24,.cycle 1,.braid 0 0 0,.cycle 26,.cycle 5,.insert 1 .positive,.cycle
     24,.cycle 3,.braid 0 0 0,.cycle 26,.cycle 2,.exposeCycle 1,.cycle 28,.cycle 27,.braid 0 0
     0,.cycle 8,.braid 0 0 0,.cycle 21,.cycle 7,.exposeCycle 1,.cycle 28,.cycle 22,.cycle
     10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle 8,.braid 0 0 0,.cycle 21,.cycle 12,.insert 1
     .positive,.cycle 19,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 30,.cycle
     22,.cycle 7,.braid 0 0 0,.cycle 24,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 14,.exposeCycle
     1,.cycle 30,.cycle 17,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 15,.braid 0 0 0,.cycle
     16,.cycle 19,.insert 1 .positive,.cycle 14,.cycle 17,.braid 0 0 0,.cycle 16,.cycle
     16,.exposeCycle 1,.cycle 32,.cycle 17,.cycle 14,.braid 0 0 0,.cycle 19,.cycle 28,.braid 0 0
     0,.cycle 5,.cycle 27,.exposeCycle 1,.cycle 32,.cycle 6,.cycle 30,.exposeCycle 1,.cycle 32,.cycle
     3,.cycle 28,.braid 0 0 0,.cycle 5,.cycle 32,.insert 1 .positive,.cycle 3,.cycle 30,.braid 0 0
     0,.cycle 5,.cycle 29,.exposeCycle 1,.cycle 34,.cycle 6,.cycle 27,.braid 0 0 0,.cycle 8,.cycle
     6,.cancel 0 0,.cycle 27,.cycle 5,.cancel 0 0,.cycle 26,.cycle 4,.cancel 0 0,.cycle 25,.cycle
     7,.cancel 0 0,.cycle 20,.cycle 6,.cancel 0 0,.cycle 19,.cycle 5,.cancel 0 0,.cycle 18,.cycle 3],
     .flype 0 3 15 false, .fixed 3 [.cycle 20,.cycle 17,.insert 1 .positive,.cycle 8,.cycle
     18,.insert 0 .positive,.cycle 9,.cycle 19,.insert 1 .negative,.cycle 10,.cycle 24,.insert 1
     .positive,.cycle 7,.cycle 25,.insert 0 .positive,.cycle 8,.cycle 26,.insert 1 .negative,.cycle
     9,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 34,.cycle 33,.cycle 3,.braid 0 0 0,.cycle
     32,.cycle 5,.cancel 0 0,.cycle 28,.cycle 1,.braid 0 0 0,.cycle 32,.cycle 3,.exposeCycle 1,.cycle
     32,.cycle 30,.exposeCycle 1,.cycle 32,.cycle 1,.braid 0 0 0,.cycle 32,.cycle 11,.braid 0 0
     0,.cycle 22,.cycle 13,.exposeCycle 1,.cycle 32,.cycle 20,.cycle 14,.braid 0 0 0,.cycle 19,.cycle
     16,.cancel 0 0,.cycle 15,.cycle 12,.braid 0 0 0,.cycle 19,.cycle 14,.exposeCycle 1,.cycle
     30,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 12,.braid 0 0 0,.cycle
     19,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle
     19,.braid 0 0 0,.cycle 12,.cycle 21,.cancel 0 0,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 12,.cycle
     19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle
     17,.braid 0 0 0,.cycle 12,.cycle 21,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle 1,.cycle
     28,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 5,.cycle 26,.cancel 0 0,.cycle 1,.cycle 22,.braid 0 0
     0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle 21,.exposeCycle 1,.cycle 26,.cycle
     6,.cycle 22,.braid 0 0 0,.cycle 5, .cycle 27,.insert 0 .negative,.cycle 2,.cycle 28,.insert 1
     .negative,.cycle 3,.cycle 29,.insert 2 .negative,.cycle 4,.cycle 30,.cycle 30,.insert 1
     .negative,.cycle 5,.cycle 31,.insert 2 .negative,.cycle 6,.cycle 25,.braid 0 0 0,.cycle
     12,.cycle 24,.exposeCycle 1,.cycle 36,.cycle 13,.cycle 27,.exposeCycle 1,.cycle 36,.cycle
     10,.cycle 25,.braid 0 0 0,.cycle 12,.cycle 28,.cancel 0 0,.cycle 7,.cycle 27,.cancel 0 0,.cycle
     6,.cycle 20,.braid 0 0 0,.cycle 13,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle
     22,.exposeCycle 1,.cycle 32,.cycle 11,.cycle 20,.braid 0 0 0,.cycle 13,.cycle 23,.cancel 0
     0,.cycle 8,.cycle 22,.cancel 0 0,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 14,.cycle
     14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 28,.cycle 12,.cycle
     15,.braid 0 0 0,.cycle 14,.cycle 18,.cancel 0 0,.cycle 9,.cycle 17,.cancel 0 0,.cycle 8,.cycle
     11,.braid 0 0 0,.cycle 14,.cycle 13,.cancel 0 0,.cycle 10,.cycle 12,.cancel 0 0,.cycle 9,.cycle
     12,.insert 1 .negative,.cycle 11,.cycle 13,.insert 2 .negative,.cycle 12,.cycle 10,.braid 0 0
     0,.cycle 15,.cycle 12,.exposeCycle 1,.cycle 24,.cycle 13,.cycle 9,.braid 0 0 0,.cycle 16,.cycle
     11,.exposeCycle 1,.cycle 24,.cycle 14,.cycle 8,.braid 0 0 0,.cycle 17,.cycle 10,.exposeCycle
     1,.cycle 24,.cycle 15,.cycle 4,.braid 0 0 0,.cycle 21,.cycle 3,.exposeCycle 1,.cycle 24,.cycle
     22,.cycle 6,.exposeCycle 1,.cycle 24,.cycle 19,.cycle 4,.braid 0 0 0,.cycle 21,.cycle 7,.cancel
     0 0,.cycle 16,.cycle 6,.cancel 0 0,.cycle 15,.cycle 5,.cancel 0 0,.cycle 14,.cycle 5,.insert 2
     .negative,.cycle 16,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0
     0,.cycle 15,.insert 0 .negative,.cycle 2,.cycle 16,.insert 1 .negative,.cycle 3,.cycle
     17,.insert 2 .negative,.cycle 4,.cycle 18,.cycle 14,.braid 0 0 0,.cycle 7,.cycle 13,.exposeCycle
     1,.cycle 20,.cycle 8,.cycle 16,.exposeCycle 1,.cycle 20,.cycle 5,.cycle 14,.braid 0 0 0,.cycle
     7,.cycle 17,.cancel 0 0,.cycle 2,.cycle 16,.cancel 0 0,.cycle 1,.cycle 12,.exposeCycle 1,.cycle
     16,.cycle 5,.cycle 13,.braid 0 0 0,.cycle 4,.cycle 11,.exposeCycle 1,.cycle 16,.cycle 6,.cycle
     12,.braid 0 0 0,.cycle 5,.cycle 10,.exposeCycle 1,.cycle 16,.cycle 7,.cycle 11,.braid 0 0
     0,.cycle 6,.cycle 9,.exposeCycle 1,.cycle 16,.cycle 8,.cycle 10,.braid 0 0 0,.cycle 7,.cycle
     8,.braid 0 0 0,.cycle 9,.cycle 10,.exposeCycle 1,.cycle 16,.cycle 7,.cycle 7,.exposeCycle
     1,.cycle 16,.cycle 10,.cycle 8,.braid 0 0 0,.cycle 9,.cycle 6,.cancel 0 0,.cycle 9,.cycle
     6,.insert 0 .negative,.cycle 11,.cycle 7,.insert 1 .negative,.cycle 12,.cycle 8,.insert 2
     .negative,.cycle 13,.cycle 5,.cancel 0 0,.cycle 14,.cycle 5,.insert 0 .negative,.cycle 16,.cycle
     6,.insert 1 .negative,.cycle 17,.cycle 7,.insert 2 .negative,.cycle 18,.cycle 4,.cancel 0
     0,.cycle 19,.cycle 4,.insert 0 .negative,.cycle 21,.cycle 5,.insert 1 .negative,.cycle 22,.cycle
     6,.insert 2 .negative,.cycle 23,.cycle 3,.exposeCycle 1,.cycle 28,.cycle 26,.cycle 4,.braid 0 0
     0,.cycle 25,.cycle 2,.cancel 0 0,.cycle 25,.cycle 1,.cancel 0 0,.cycle 24,.cancel 0 0, .cycle
     21,.cycle 2,.insert 1 .positive,.cycle 23,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 15,.braid 0
     0 0, .cycle 1,.braid 0 0 0, .cycle 23,.insert 2 .positive,.cycle 2,.cycle 24,.insert 1
     .positive,.cycle 3,.cycle 25,.insert 0 .positive,.cycle 4,.cycle 26,.cycle 25,.exposeCycle
     1,.cycle 28,.cycle 4,.cycle 26,.braid 0 0 0,.cycle 3,.cycle 24,.cancel 0 0,.cycle 3,.cycle
     23,.cancel 0 0,.cycle 2,.cycle 19,.cancel 0 0,.cycle 4,.cycle 18,.cancel 0 0,.cycle 3,.cycle
     14,.cancel 0 0,.cycle 5,.cycle 13,.cancel 0 0,.cycle 4,.cycle 9,.cancel 0 0,.cycle 6,.cycle
     8,.cancel 0 0,.cycle 5,.cycle 9,.insert 1 .positive,.cycle 6,.cycle 10,.insert 0
     .positive,.cycle 7,.cycle 8,.braid 0 0 0,.cycle 9,.cycle 6,.braid 0 0 0,.cycle 11,.cycle
     5,.exposeCycle 1,.cycle 16,.cycle 12,.cycle 8,.exposeCycle 1,.cycle 16,.cycle 9,.cycle 6,.braid
     0 0 0,.cycle 11,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 6,.exposeCycle 1,.cycle 16,.cycle
     11,.cycle 3,.exposeCycle 1,.cycle 16,.cycle 14,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 2,.cancel
     0 0,.cycle 13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle 2], .trim
     10 false, .fixed 2 [.cycle 1,.cycle 8,.cancel 0 0,.cycle 8,.insert 0 .negative,.cycle 2,.cycle
     9,.insert 1 .negative,.cycle 3,.cycle 10,.cycle 9,.braid 0 0 0,.cycle 3,.cycle 8,.braid 0 0
     0,.cycle 4,.cycle 7,.cancel 0 0,.cycle 3,.cycle 7,.insert 0 .negative,.cycle 5,.cycle 8,.insert
     1 .negative,.cycle 6,.cycle 6,.cancel 0 0,.cycle 6,.cycle 6,.insert 0 .negative,.cycle 8,.cycle
     7,.insert 1 .negative,.cycle 9,.cycle 5,.cancel 0 0,.cycle 9,.cycle 5,.insert 0 .negative,.cycle
     11,.cycle 6,.insert 1 .negative,.cycle 12,.cycle 2,.braid 0 0 0,.cycle 16,.cycle 4,.cancel 0
     0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_3_checked : checkDetectionReplayTable shortenings373_3 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
