import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_7 : ShorteningTable 3 :=
  [([p 0,p 0,m 1,m 1,m 1,p 2,p 1,m 0,p 1,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 1,m 1,m 1,m 0,m 2,p 1,m 2,p 1,p 1,p 2],
    [.flype 0 2 6 true, .fixed 3 [.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle
     3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0
     .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 19,.braid 0 0 0,
     .cycle 3,.cancel 0 0, .exposeCycle 1,.cycle 18, .cycle 6,.cycle 4,.insert 2 .negative,.cycle 17,
     .cycle 5,.cycle 4,.insert 2 .negative,.cycle 19, .cycle 5,.cycle 4,.insert 2 .negative,.cycle
     21, .cycle 5,.cycle 4,.insert 2 .negative,.cycle 23, .cycle 5,.cancel 0 0, .cycle 2,.cycle
     2,.insert 2 .positive,.cycle 25,.braid 0 0 0, .cycle 1,.cycle 1,.braid 0 0 0,.cycle 26, .cycle
     19,.cycle 4,.exposeCycle 1,.cycle 26,.cycle 23,.cycle 2,.braid 0 0 0,.cycle 25,.cycle 2,.insert
     2 .negative,.cycle 27, .cycle 29,.insert 0 .negative,.cycle 2,.cycle 30,.insert 1
     .negative,.cycle 3,.cycle 31,.insert 2 .negative,.cycle 4,.cycle 32,.cycle 28,.braid 0 0
     0,.cycle 7,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle 30,.exposeCycle 1,.cycle 34,.cycle
     5,.cycle 28,.braid 0 0 0,.cycle 7,.cycle 31,.cancel 0 0,.cycle 2,.cycle 30,.cancel 0 0,.cycle
     1,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle
     25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 26,.cancel 0
     0,.cycle 3,.cycle 25,.cancel 0 0,.cycle 2,.cycle 18,.braid 0 0 0,.cycle 9,.cycle 17,.exposeCycle
     1,.cycle 26,.cycle 10,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 18,.braid 0 0 0,.cycle
     9,.cycle 21,.cancel 0 0,.cycle 4,.cycle 20,.cancel 0 0,.cycle 3,.cycle 16,.exposeCycle 1,.cycle
     22,.cycle 7,.cycle 17,.braid 0 0 0,.cycle 6,.cycle 15,.braid 0 0 0,.cycle 8,.cycle
     17,.exposeCycle 1,.cycle 22,.cycle 6,.cycle 14,.exposeCycle 1,.cycle 22,.cycle 9,.cycle
     15,.braid 0 0 0,.cycle 8,.cycle 13,.exposeCycle 1,.cycle 22,.cycle 10,.cycle 14,.braid 0 0
     0,.cycle 9,.cycle 12,.braid 0 0 0,.cycle 11,.cycle 14,.exposeCycle 1,.cycle 22,.cycle 9,.cycle
     11,.braid 0 0 0,.cycle 12,.cycle 13,.exposeCycle 1,.cycle 22,.cycle 10,.cycle 7,.braid 0 0
     0,.cycle 16,.cycle 6,.exposeCycle 1,.cycle 22,.cycle 17,.cycle 9,.exposeCycle 1,.cycle 22,.cycle
     14,.cycle 7,.braid 0 0 0,.cycle 16,.cycle 10,.cancel 0 0,.cycle 11,.cycle 9,.cancel 0 0,.cycle
     10,.cycle 5,.exposeCycle 1,.cycle 18,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 13,.cycle 4,.braid 0
     0 0,.cycle 15,.cycle 6,.exposeCycle 1,.cycle 18,.cycle 13,.cycle 3,.exposeCycle 1,.cycle
     18,.cycle 16,.cycle 4,.braid 0 0 0,.cycle 15,.cycle 2,.cancel 0 0,.cycle 15,.cycle 1,.cancel 0
     0,.cycle 14,.cancel 0 0, .cycle 10], .flype 0 3 6 false, .fixed 3 [.cycle 13, .cycle 13,.insert
     2 .positive,.cycle 2,.cycle 14,.insert 1 .positive,.cycle 3,.cycle 15,.insert 0 .positive,.cycle
     4,.cycle 16,.cycle 15,.braid 0 0 0,.cycle 4,.cycle 14,.exposeCycle 1,.cycle 18,.cycle 5,.cycle
     17,.exposeCycle 1,.cycle 18,.cycle 2,.cycle 15,.braid 0 0 0,.cycle 4,.cycle 13,.braid 0 0
     0,.cycle 6,.cycle 15,.exposeCycle 1,.cycle 18,.cycle 4,.cycle 12,.braid 0 0 0,.cycle 7,.cycle
     14,.exposeCycle 1,.cycle 18,.cycle 5,.cycle 11,.exposeCycle 1,.cycle 18,.cycle 8,.cycle
     12,.braid 0 0 0,.cycle 7,.cycle 10,.exposeCycle 1,.cycle 18,.cycle 9,.cycle 11,.braid 0 0
     0,.cycle 8,.cycle 9,.cancel 0 0,.cycle 8,.cycle 11,.insert 2 .positive,.cycle 8,.cycle
     12,.insert 1 .positive,.cycle 9,.cycle 13,.insert 0 .positive,.cycle 10,.cycle 10,.exposeCycle
     1,.cycle 22,.cycle 13,.cycle 11,.braid 0 0 0,.cycle 12,.cycle 9,.braid 0 0 0,.cycle 14,.cycle
     11,.exposeCycle 1,.cycle 22,.cycle 12,.cycle 8,.cancel 0 0,.cycle 13,.cycle 10,.insert 2
     .positive,.cycle 13,.cycle 11,.insert 1 .positive,.cycle 14,.cycle 12,.insert 0 .positive,.cycle
     15,.cycle 9,.exposeCycle 1,.cycle 26,.cycle 18,.cycle 10,.braid 0 0 0,.cycle 17,.cycle 8,.braid
     0 0 0,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 7,.cancel 0 0,.cycle
     18,.cycle 9,.insert 2 .positive,.cycle 18,.cycle 10,.insert 1 .positive,.cycle 19,.cycle
     11,.insert 0 .positive,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle 9,.braid 0 0
     0,.cycle 22,.cycle 7,.braid 0 0 0,.cycle 24,.cycle 9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle
     6,.braid 0 0 0,.cycle 25,.cycle 5,.exposeCycle 1,.cycle 30,.cycle 26,.cycle 8,.exposeCycle
     1,.cycle 30,.cycle 23,.cycle 6,.braid 0 0 0,.cycle 25,.cycle 4,.braid 0 0 0,.cycle 27,.cycle
     6,.exposeCycle 1,.cycle 30,.cycle 25,.cycle 3,.cancel 0 0,.cycle 26,.cycle 5,.insert 2
     .positive,.cycle 26,.cycle 6,.insert 1 .positive,.cycle 27,.cycle 7,.insert 0 .positive,.cycle
     28,.cycle 4,.exposeCycle 1,.cycle 34,.cycle 31,.cycle 5,.braid 0 0 0,.cycle 30,.cycle 3,.braid 0
     0 0,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 34,.cycle 30,.cycle 2,.cancel 0 0,.cycle 31,.cycle
     1,.cancel 0 0,.cycle 30,.cancel 0 0, .cycle 4,.cancel 0 0,.cycle 23,.cycle 3,.cancel 0 0,.cycle
     22,.cycle 2,.exposeCycle 1,.cycle 24,.cycle 23, .cycle 22,.cycle 2,.cancel 0 0,.cycle 21,.cycle
     1,.cancel 0 0,.cycle 20,.cancel 0 0, .cycle 18,.exposeCycle 1,.cycle 18, .cycle 1,.cycle
     2,.braid 0 0 0,.cycle 17,.cycle 1,.exposeCycle 1,.cycle 18,.cycle 18,.cycle 4,.exposeCycle
     1,.cycle 18,.cycle 15,.cycle 2,.braid 0 0 0,.cycle 17,.cycle 6,.insert 1 .positive,.cycle
     15,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 1,.braid 0
     0 0,.cycle 20, .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle 3,.braid
     0 0 0,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.exposeCycle 1,.cycle 20,.cycle
     18,.cycle 5,.cancel 0 0,.cycle 14,.cycle 4,.cancel 0 0,.cycle 13,.exposeCycle 1,.cycle 16,.cycle
     1,.braid 0 0 0,.cycle 16, .cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle
     15,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 1,.braid 0 0 0,.cycle 16,.cycle 3,.exposeCycle
     1,.cycle 16,.cycle 14,.cycle 5,.cancel 0 0,.cycle 10,.cycle 4,.cancel 0 0,.cycle 9,.exposeCycle
     1,.cycle 12,.cycle 1,.braid 0 0 0,.cycle 12, .cycle 1,.cycle 2,.cancel 0 0,.cycle 9]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_7_checked : checkDetectionReplayTable shortenings373_7 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
