import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings364 : ShorteningTable 3 :=
  [([p 0,p 0,p 1,m 2,p 1,m 2,m 1,m 1,m 2,p 1,m 0,p 1,p 2],
    [.flype 0 2 10 true, .fixed 3 [.cycle 10, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
     0 0]]),
   ([p 0,p 0,p 1,p 2,m 1,p 2,m 1,m 1,m 2,m 1,p 0,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,p 2,m 1,p 2,m 1,m 1,p 2,m 1,p 0,m 1,m 2],
    [.fixed 3 [.cycle 8,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.exposeCycle 1,.cycle 14,
     .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 2,.cycle 2,.insert
     1 .positive,.cycle 15,.braid 0 0 0], .flype 15 2 13 true, .fixed 3 [.cycle 14,.cycle
     2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 3,.insert 1 .positive,.cycle 16,.cycle 1,.braid 0 0
     0,.cycle 18,.exposeCycle 1,.cycle 18, .cycle 1,.cycle 4,.cancel 0 0,.cycle 13,.cycle 3,.cancel 0
     0,.cycle 12,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13], .flype 12 3 6 true, .fixed 3
     [.exposeCycle 1,.cycle 14,.cycle 4,.insert 0 .positive,.cycle 13,.cycle 3,.exposeCycle 1,.cycle
     16,.cycle 14,.cycle 1,.braid 0 0 0,.cycle 16, .cycle 5,.cancel 0 0, .cycle 7,.cycle 2,.cancel 0
     0,.cycle 11,.cycle 1,.cancel 0 0,.cycle 10,.exposeCycle 1,.cycle 10]]),
   ([p 0,p 0,p 1,p 2,m 1,p 2,m 1,m 1,m 2,m 1,p 0,m 1,m 2],
    [.fixed 3 [.cycle 7, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,p 1,m 2,m 1,m 1,m 1,m 0,p 2,m 1,p 2],
    [.flype 0 2 9 true, .fixed 3 [.cycle 8, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 2, .braid
     0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,p 2,p 1,p 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,m 2,p 1,p 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,p 1,p 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,p 1,p 1,m 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.flype 0 2 9 true, .fixed 3 [.cycle 8, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 2, .braid
     0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 2,m 1,m 1,m 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,p 2,m 1,m 1,m 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,m 2,m 1,m 1,m 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,m 1,m 1,m 2,m 1,m 1,p 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,p 1,p 1,p 2,p 1,p 1,m 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,p 1,p 1,m 2,m 1,m 1,m 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 1,m 2,m 1,m 1,p 2,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 2,p 1,m 2,m 1,m 1,m 0,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 2,.insert 2 .negative, .cycle 12,.exposeCycle 1,.cycle 14, .cycle
     1,.exposeCycle 1,.cycle 14, .cycle 1,.cancel 0 0, .cycle 7,.exposeCycle 1,.cycle 12, .cycle
     1,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0
     .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 4,.insert 2 .negative, .cycle
     1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15,
     .cycle 3,.cancel 0 0, .cycle 7,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle
     11, .cycle 1,.cycle 1,.braid 0 0 0,.cycle 12, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2
     [.cycle 1,.cycle 10,.cancel 0 0]]),
   ([p 0,p 0,m 1,p 2,m 1,p 2,p 1,p 1,p 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
     .cycle 2,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2 .negative,.cycle
     15, .cycle 3,.cancel 0 0, .cycle 2,.cycle 2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle
     3,.braid 0 0 0, .cycle 3,.cycle 2,.insert 2 .positive,.cycle 17,.braid 0 0 0, .cycle 19,.insert
     2 .positive,.cycle 2,.cycle 20,.insert 1 .positive,.cycle 3,.cycle 21,.insert 0 .positive,.cycle
     4,.cycle 22,.cycle 21,.cancel 0 0,.cycle 2,.cycle 23,.insert 1 .positive,.cycle 2,.cycle
     21,.braid 0 0 0,.cycle 4,.cycle 18,.cancel 0 0,.cycle 5,.cycle 20,.insert 1 .positive,.cycle
     5,.cycle 18,.braid 0 0 0,.cycle 7,.cycle 15,.exposeCycle 1,.cycle 24,.cycle 10,.cycle 16,.braid
     0 0 0,.cycle 9,.cycle 14,.exposeCycle 1,.cycle 24,.cycle 11,.cycle 15,.braid 0 0 0,.cycle
     10,.cycle 13,.cancel 0 0,.cycle 10,.cycle 12,.cancel 0 0,.cycle 9,.cycle 13,.insert 1
     .positive,.cycle 10,.cycle 14,.insert 0 .positive,.cycle 11,.cycle 12,.braid 0 0 0,.cycle
     13,.cycle 10,.cancel 0 0,.cycle 13,.cycle 9,.cancel 0 0,.cycle 12,.cycle 10,.insert 1
     .positive,.cycle 13,.cycle 11,.insert 0 .positive,.cycle 14,.cycle 9,.braid 0 0 0,.cycle
     16,.cycle 7,.exposeCycle 1,.cycle 24,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 17,.cycle 6,.cancel
     0 0,.cycle 17,.cycle 5,.cancel 0 0,.cycle 16,.cycle 6,.insert 1 .positive,.cycle 17,.cycle
     7,.insert 0 .positive,.cycle 18,.cycle 5,.braid 0 0 0,.cycle 20,.cycle 3,.braid 0 0 0,.cycle
     22,.cycle 5,.exposeCycle 1,.cycle 24,.cycle 20,.cycle 2,.cancel 0 0,.cycle 21,.cycle 1,.cancel 0
     0,.cycle 20,.cancel 0 0,.cycle 1], .trim 18 false, .fixed 2 [.cycle 18,.insert 0
     .negative,.cycle 2,.cycle 19,.insert 1 .negative,.cycle 3,.cycle 20,.cycle 17,.braid 0 0
     0,.cycle 5,.cycle 19,.cancel 0 0,.cycle 1,.cycle 18,.cancel 0 0,.cycle 18,.insert 1
     .negative,.cycle 2,.cycle 14,.braid 0 0 0,.cycle 6,.cycle 16,.cancel 0 0,.cycle 2,.cycle
     15,.cancel 0 0,.cycle 1,.cycle 15,.insert 1 .negative,.cycle 3,.cycle 13,.braid 0 0 0,.cycle
     5,.cycle 12,.braid 0 0 0,.cycle 6,.cycle 9,.braid 0 0 0,.cycle 9,.cycle 11,.cancel 0 0,.cycle
     5,.cycle 6,.braid 0 0 0,.cycle 10,.cycle 8,.cancel 0 0,.cycle 6,.cycle 5,.braid 0 0 0,.cycle
     9,.cycle 2,.braid 0 0 0,.cycle 12,.cycle 4,.cancel 0 0,.cycle 8,.cycle 1,.cancel 0 0,.cycle
     9,.cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,p 2,p 1,m 0,p 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,m 2,p 1,m 0,p 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,p 1,p 2,p 1,m 0,p 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,m 1,m 0,p 2,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,m 0,p 2,m 1,p 2,m 1,p 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,m 0,p 2,m 1,p 2,m 1,p 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 2,m 1,m 1,p 0,m 2,p 1,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 2,p 1,m 2,p 1,m 0,m 2,p 1,p 1,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,m 2,p 1,m 0,p 1,m 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,m 1,m 1,m 0,p 2,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,m 1,m 1,p 0,m 2,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,m 2,m 1,m 1,p 0,m 2,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,p 1,m 0,p 2,m 1,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,p 1,p 1,p 0,m 2,m 1,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,p 1,m 0,m 2,m 1,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 1,m 0,m 2,p 1,p 0,m 2,m 1,m 1,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,p 0,m 2,p 1,m 0,m 2,m 1,m 1,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,p 0,p 2,m 1,m 0,p 2,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,m 1,p 0,p 2,m 1,m 0,p 2,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,m 1,m 0,m 2,p 1,p 0,m 2,p 1,p 1,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,m 0,m 2,p 1,m 0,m 2,p 1,p 1,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,m 1,m 0,p 2,m 1,p 0,p 2,p 1,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,p 0,p 2,m 1,m 0,p 2,p 1,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,m 0,p 2,m 1,m 0,p 2,p 1,p 1,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,m 1,m 0,p 2,m 1,p 0,p 2,p 1,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,p 0,p 2,m 1,m 0,p 2,p 1,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 1,m 0,p 2,m 1,m 0,p 2,p 1,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,p 1,m 0,m 2,p 1,m 2,m 1,m 1,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,m 1,p 0,p 2,m 1,m 1,p 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,m 0,m 2,p 1,p 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,m 1,p 0,p 2,m 1,m 1,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 2,m 1,p 0,m 1,m 2,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,p 1,m 0,p 1,m 2,m 1,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 0,p 2,p 2,m 1,m 1,p 2,m 1,p 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,m 2,p 1,p 1,m 2,p 1,m 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,p 2,m 1,m 1,p 2,p 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 1,p 1,m 2,m 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 1,m 2,m 1,m 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 1,p 2,p 1,p 1,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 1,p 2,m 1,p 2,m 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 1,m 2,p 1,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 2,m 1,m 0,p 2,m 1,p 2,m 1,m 1,m 1,m 1,p 2],
    [.fixed 3 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,m 2,m 2,m 1,m 1,p 2,p 1,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,m 2,m 2,m 1,m 1,m 2,p 1,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,p 2,m 1,m 1,m 2,m 1,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,p 0,m 2,m 1,m 1,m 2,m 2,p 1,p 1,p 1,p 2],
    [.fixed 3 [.cycle 6,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle
     2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 2,.exposeCycle
     1,.cycle 14, .cycle 1,.exposeCycle 1,.cycle 14, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15,
     .cycle 3,.exposeCycle 1,.cycle 16, .cycle 1,.cancel 0 0, .cycle 1,.braid 0 0 0,.cycle 3,.braid 0
     0 0,.cycle 12,.cycle 10,.braid 0 0 0,.cycle 5,.cycle 2,.cancel 0 0,.cycle 11,.cycle 1], .flype 0
     2 8 false, .fixed 3 [.cycle 12,.cycle 9,.insert 1 .positive,.cycle 6,.braid 0 0 0,.cycle
     7,.braid 0 0 0,.cycle 8,.cycle 10,.braid 0 0 0,.cycle 5, .cycle 15,.insert 2 .positive,.cycle
     2,.cycle 16,.insert 1 .positive,.cycle 3,.cycle 17,.insert 0 .positive,.cycle 4,.cycle 18,.cycle
     17,.braid 0 0 0,.cycle 4,.cycle 19,.exposeCycle 1,.cycle 20,.cycle 2,.cycle 16,.exposeCycle
     1,.cycle 20,.cycle 5,.cycle 17,.braid 0 0 0,.cycle 4,.cycle 15,.cancel 0 0,.cycle 4,.cycle
     14,.cancel 0 0,.cycle 3,.cycle 15,.insert 1 .positive,.cycle 4,.cycle 16,.insert 0
     .positive,.cycle 5,.cycle 14,.braid 0 0 0,.cycle 7,.cycle 12,.cancel 0 0,.cycle 7,.cycle
     11,.cancel 0 0,.cycle 6,.cycle 12,.insert 1 .positive,.cycle 7,.cycle 13,.insert 0
     .positive,.cycle 8,.cycle 11,.braid 0 0 0,.cycle 10,.cycle 9,.exposeCycle 1,.cycle 20,.cycle
     12,.cycle 10,.braid 0 0 0,.cycle 11,.cycle 8,.exposeCycle 1,.cycle 20,.cycle 13,.cycle 9,.braid
     0 0 0,.cycle 12,.cycle 7,.braid 0 0 0,.cycle 14,.cycle 9,.exposeCycle 1,.cycle 20,.cycle
     12,.cycle 6,.braid 0 0 0,.cycle 15,.cycle 8,.exposeCycle 1,.cycle 20,.cycle 13,.cycle 5,.cancel
     0 0,.cycle 14,.cycle 4,.cancel 0 0,.cycle 13,.cycle 5,.insert 1 .positive,.cycle 14,.cycle
     6,.insert 0 .positive,.cycle 15,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle
     17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0, .cycle 3], .flype 0 2 11 false, .fixed 3 [.cycle
     15, .cycle 15,.insert 0 .negative,.cycle 2,.cycle 16,.insert 1 .negative,.cycle 3,.cycle
     17,.insert 2 .negative,.cycle 4,.cycle 18,.cycle 15,.braid 0 0 0,.cycle 6,.cycle 17,.cancel 0
     0,.cycle 2,.cycle 17,.insert 2 .negative,.cycle 4,.cycle 14,.exposeCycle 1,.cycle 20,.cycle
     7,.cycle 15,.braid 0 0 0,.cycle 6,.cycle 13,.exposeCycle 1,.cycle 20,.cycle 8,.cycle 14,.braid 0
     0 0,.cycle 7,.cycle 12,.braid 0 0 0,.cycle 9,.cycle 14,.exposeCycle 1,.cycle 20,.cycle 7,.cycle
     9,.braid 0 0 0,.cycle 12,.cycle 11,.cancel 0 0,.cycle 8,.cycle 11,.insert 2 .negative,.cycle
     10,.cycle 6,.braid 0 0 0,.cycle 15,.cycle 8,.cancel 0 0,.cycle 11,.cycle 8,.insert 2
     .negative,.cycle 13,.cycle 5,.braid 0 0 0,.cycle 16,.cycle 7,.exposeCycle 1,.cycle 20,.cycle
     14,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 6,.exposeCycle 1,.cycle 20,.cycle 15,.cycle
     3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle
     17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0, .cycle 11,.braid 0 0 0,.cycle 2,.cancel 0
     0,.cycle 11, .cycle 1,.cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,p 2,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,m 0,p 2,p 1,p 1,m 2,m 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 2,m 1,m 0,p 2,m 1,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 1,m 1,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,m 1,m 1,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 1,m 1,p 2,p 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,m 0,m 2,m 1,m 1,m 1,m 2,m 2,p 1,p 1,p 2],
    [.flype 0 2 3 true, .fixed 3 [.braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11, .braid 0 0 0,
     .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,p 2,p 1,p 1,p 1,m 2,m 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 4,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 17, .cycle 3,.cancel 0 0,
     .cycle 2,.insert 2 .negative, .cycle 14,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0
     0,.cycle 15, .cycle 1,.cancel 0 0, .cycle 10,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11, .cycle
     10,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,m 1,m 0,p 2,p 2,m 1,m 1,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 1,m 2,m 1,m 1,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,m 2,m 1,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,m 1,m 2,m 1,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 1,m 1,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 1,m 1,m 2,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,p 1,p 2,m 1,m 1,m 2,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,p 1,m 2,m 1,m 1,m 2,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true])]

private theorem shortenings364_checked : checkShorteningTable shortenings364 = true := by
  decide +kernel

def finish364 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings364 w

theorem finish364_sound (w : BraidWord 3) (accepted : finish364 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings364 shortenings364_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
