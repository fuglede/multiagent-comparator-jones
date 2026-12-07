import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings553_3 : ShorteningTable 3 :=
  [([p 0,p 0,m 1,p 0,m 2,m 1,p 0,p 0,m 1,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 9,.exposeCycle 1,.cycle 12, .cycle
     1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cancel 0
     0, .cycle 7,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle
     1,.braid 0 0 0,.cycle 12, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2 [.cycle 1,.cycle
     10,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,m 0,m 0,m 1,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 8, .exposeCycle 2, .cycle 1,
     .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,p 0,p 0,m 1,m 1,m 1,m 2,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 10, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 0,m 0,m 1,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,m 1,m 0,m 0,p 1,p 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,m 2,m 1,m 0,m 0,p 1,p 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,p 1,m 0,m 0,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 0,m 0,p 1,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 0,m 1,p 2,p 1,m 0,m 0,m 1,m 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 2,p 1,m 0,m 0,m 1,m 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 2,p 1,m 0,m 0,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,m 1,m 0,m 0,m 1,m 0,p 2,p 2,m 1,p 2,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,p 0,m 1,m 0,p 2,p 2,m 1,p 2,m 1,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 12, .braid 0 0 0], .flype 10 2 4 true, .fixed 3 [.cycle
     12, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,m 1,m 0,p 2,m 1,p 2,p 2,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,p 0,m 1,m 0,p 2,m 1,p 2,p 2,m 1,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0], .flype 2 3 11 false, .fixed 3 [.cycle
     11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,m 1,m 0,p 2,p 2,p 1,p 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 2,m 2,p 1,p 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,p 2,p 2,m 1,m 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,m 2,m 2,p 1,p 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,p 2,p 2,m 1,m 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,m 1,m 0,m 2,p 1,p 1,p 2,p 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 2,m 1,m 1,p 2,p 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 2,p 1,p 1,m 2,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,p 2,m 1,m 1,p 2,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,p 2,p 1,p 1,m 2,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,p 2,p 1,m 0,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,p 2,p 1,m 0,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,p 2,p 1,m 0,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4,
     .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,m 0,p 2,p 1,m 0,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 0,m 1,m 2,p 1,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,p 2,m 1,m 0,p 2,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,p 1,m 0,m 2,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 2, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,p 2,m 1,p 0,m 1,m 1,m 2,m 2,p 1],
    [.flype 10 2 8 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10,
     .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,p 1,m 0,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,p 2,m 1,p 0,m 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 9,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 4,.cycle 2,.insert 1 .positive,.cycle
     15,.braid 0 0 0, .cycle 7,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 10,.braid 0 0
     0,.cycle 7,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1], .flype 0 2 8 false, .fixed 3 [.cycle
     14,.cycle 9,.insert 1 .positive,.cycle 8,.braid 0 0 0,.cycle 7,.braid 0 0 0,.cycle 10,.cycle
     10,.braid 0 0 0,.cycle 7], .flype 3 4 12 true, .fixed 3 [.exposeCycle 1,.cycle 16,.cycle
     1,.insert 1 .negative,.cycle 18,.cycle 2,.insert 2 .negative,.cycle 19, .cycle 18,.cycle
     2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0, .cycle 1,.braid 0 0 0,.cycle
     14,.cycle 4,.cancel 0 0,.cycle 9,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 1,.braid 0 0 0,.cycle
     12,.exposeCycle 1,.cycle 12,.cycle 3,.exposeCycle 1,.cycle 12,.cycle 10,.cycle 1,.braid 0 0
     0,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 10,.cycle 3,.braid 0 0 0,.cycle 12,.cycle
     2,.exposeCycle 1,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4], .trim 14 false, .fixed 2 [.cycle
     3,.cycle 10,.cancel 0 0,.cycle 2,.cycle 9,.cancel 0 0,.cycle 1,.cycle 8,.cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,p 2,m 1,p 0,m 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 2,m 1,m 1,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,m 1,m 1,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 2,m 1,m 1,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,m 1,m 1,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,p 2,p 1,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,p 1,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,p 2,p 1,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,p 1,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 2,p 1,p 1,p 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,p 2,p 2,m 1,m 1,p 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 1,m 2,m 2,p 1,m 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 1,p 2,p 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,p 2,p 1,p 1,m 2,m 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 1,m 2,p 1,m 2,m 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,m 2,m 2,m 1,m 1,m 1,p 2,p 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 2,p 2,m 1,m 1,m 1,m 2,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 2,m 1,p 2,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 1,m 2,m 2,m 1,m 1,p 2,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 1,p 2,m 1,p 2,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,p 2,m 1,m 1,m 1,m 2,m 2,p 1],
    [.flype 10 2 9 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 1,m 1,p 2,p 2,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 1,p 2,m 1,m 1,m 2,m 2,m 1],
    [.fixed 3 [.cycle 6, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,m 2,m 2,m 1,m 1,m 1,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0], .flype 3 2 6 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle
     1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,p 0,p 2,p 2,m 1,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 7,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cycle 2,.insert
     2 .negative,.cycle 19, .cycle 3,.cancel 0 0, .cycle 4,.cycle 2,.insert 1 .positive,.cycle
     19,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle
     4,.insert 1 .positive,.cycle 19,.cycle 5,.insert 0 .positive,.cycle 20,.cycle 3,.braid 0 0
     0,.cycle 22,.cycle 1,.braid 0 0 0,.cycle 24,.cycle 3,.exposeCycle 1,.cycle 24,.cycle
     22,.exposeCycle 1,.cycle 24,.cycle 1,.braid 0 0 0,.cycle 24, .cycle 25,.insert 2
     .positive,.cycle 2,.cycle 26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 0 .positive,.cycle
     4,.cycle 28,.cycle 27,.exposeCycle 1,.cycle 30,.cycle 4,.cycle 28,.braid 0 0 0,.cycle 3,.cycle
     26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle 27,.braid 0 0 0,.cycle 4,.cycle 25,.exposeCycle
     1,.cycle 30,.cycle 6,.cycle 26,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 30,.cycle
     7,.cycle 25,.braid 0 0 0,.cycle 6,.cycle 23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 24,.braid 0
     0 0,.cycle 7,.cycle 22,.cancel 0 0,.cycle 7,.cycle 21,.cancel 0 0,.cycle 6,.cycle 22,.insert 1
     .positive,.cycle 7,.cycle 23,.insert 0 .positive,.cycle 8,.cycle 21,.braid 0 0 0,.cycle
     10,.cycle 19,.cancel 0 0,.cycle 10,.cycle 18,.cancel 0 0,.cycle 9,.cycle 19,.insert 1
     .positive,.cycle 10,.cycle 20,.insert 0 .positive,.cycle 11,.cycle 18,.braid 0 0 0,.cycle
     13,.cycle 16,.cancel 0 0,.cycle 13,.cycle 15,.cancel 0 0,.cycle 12,.cycle 16,.insert 1
     .positive,.cycle 13,.cycle 17,.insert 0 .positive,.cycle 14,.cycle 15,.braid 0 0 0,.cycle
     16,.cycle 13,.cancel 0 0,.cycle 16,.cycle 12,.cancel 0 0,.cycle 15,.cycle 13,.insert 1
     .positive,.cycle 16,.cycle 14,.insert 0 .positive,.cycle 17,.cycle 12,.braid 0 0 0,.cycle
     19,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle
     12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 8,.braid 0 0
     0,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 7,.cancel 0 0,.cycle 22,.cycle
     6,.cancel 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0
     0,.cycle 1,.braid 0 0 0,.cycle 2], .trim 20 false, .fixed 2 [.cycle 1,.cycle 18,.cancel 0
     0,.cycle 18,.insert 0 .negative,.cycle 2,.cycle 19,.insert 1 .negative,.cycle 3,.cycle 20,.cycle
     19,.cancel 0 0,.cycle 1,.cycle 19,.insert 0 .negative,.cycle 3,.cycle 20,.insert 1
     .negative,.cycle 4,.cycle 18,.braid 0 0 0,.cycle 6,.cycle 17,.braid 0 0 0,.cycle 7,.cycle
     16,.braid 0 0 0,.cycle 8,.cycle 15,.braid 0 0 0,.cycle 9,.cycle 14,.braid 0 0 0,.cycle 10,.cycle
     11,.braid 0 0 0,.cycle 13,.cycle 13,.cancel 0 0,.cycle 9,.cycle 8,.braid 0 0 0,.cycle 14,.cycle
     10,.cancel 0 0,.cycle 10,.cycle 5,.braid 0 0 0,.cycle 15,.cycle 7,.cancel 0 0,.cycle 11,.cycle
     2,.braid 0 0 0,.cycle 16,.cycle 4,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0
     0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings553_3_checked : checkShorteningTable shortenings553_3 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
