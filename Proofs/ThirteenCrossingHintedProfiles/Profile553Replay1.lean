import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings553_1 : ShorteningTable 3 :=
  [([p 0,p 0,m 1,m 0,m 2,p 1,p 1,m 0,p 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 10,
     .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 1,p 0,m 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 1,p 0,m 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 2,m 1,m 0,m 0,m 1,m 2,p 1,m 0,p 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 2,p 1,m 0,m 0,m 1,m 2,m 1,p 0,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,p 2,p 1,m 0,m 0,m 1,m 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,m 1,m 2,p 1,m 0,m 0,m 1,m 2,p 1,m 0,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 0,m 2,m 1,m 1,p 0,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 2,p 1,p 0,m 2,p 1,p 1,m 0,p 2,m 1],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.cycle
     2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 10,.cycle 1,.braid 0
     0 0,.cycle 12, .cycle 1,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,p 1,m 0,p 1,p 0,m 2,m 2,p 1,p 1,m 0,p 2,m 1],
    [.fixed 3 [.cycle 3,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
     .cycle 4,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0,
     .cycle 3,.cancel 0 0, .cycle 10,.cycle 1,.braid 0 0 0,.cycle 12, .cycle 1,.cycle 2,.cancel 0
     0,.cycle 9]]),
   ([p 0,p 0,p 1,m 0,p 1,p 0,p 2,p 2,m 1,m 1,m 0,p 2,m 1],
    [.fixed 3 [.cycle 3,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
     .cycle 4,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0,
     .cycle 3,.cancel 0 0, .cycle 8,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle
     3,.cancel 0 0,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle
     10,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,p 1,m 0,p 1,p 0,p 2,m 1,m 1,m 0,p 2,p 2,m 1],
    [.fixed 3 [.cycle 3,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
     .cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert
     0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 10,.cycle 1,.braid 0 0 0,.cycle
     12, .cycle 1,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,p 1,m 0,p 1,p 0,p 2,p 1,p 1,m 0,m 2,m 2,m 1],
    [.fixed 3 [.cycle 3,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
     .cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 15, .cycle
     3,.exposeCycle 1,.cycle 16, .cycle 1,.cancel 0 0, .cycle 1,.cycle 2,.insert 1 .positive,.cycle
     15,.braid 0 0 0, .cycle 15,.exposeCycle 1,.cycle 16, .cycle 1,.cancel 0 0, .cycle 1,.braid 0 0
     0,.cycle 14, .cycle 1,.cycle 2,.cancel 0 0,.cycle 11, .cycle 1,.braid 0 0 0, .cycle 2], .trim 12
     true, .fixed 2 [.cycle 1,.cycle 10,.cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,p 2,p 2,m 1,p 0,m 1,m 1,p 0,m 1,m 2],
    [.fixed 3 [.cycle 12,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 4],
     .flype 0 2 10 false, .fixed 3 [.cycle 13, .cycle 10,.cycle 2,.insert 2 .negative,.cycle 13,
     .cycle 3,.exposeCycle 1,.cycle 14, .cycle 1,.cancel 0 0, .cycle 8,.cycle 1,.braid 0 0 0,.cycle
     12, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2 [.cycle 1,.cycle 10,.cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 2,m 1,p 0,m 1,m 1,p 0,m 1,p 2,p 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 9,.exposeCycle 1,.cycle 12, .cycle
     1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cancel 0
     0, .cycle 7,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle
     1,.braid 0 0 0,.cycle 12, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2 [.cycle 1,.cycle
     10,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,p 2,m 1,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 1,m 1,m 0,p 2,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 1,m 1,m 0,p 2,m 1,p 2,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,p 0,m 2,m 1,m 1,m 1,p 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 4,.exposeCycle 1,.cycle 12, .cycle 8,.exposeCycle 1,.cycle 12, .cycle
     1,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2
     .negative,.cycle 13, .cycle 3,.cancel 0 0, .insert 1 .negative, .cycle 7,.cycle 2,.insert 2
     .negative,.cycle 15, .cycle 3,.exposeCycle 1,.cycle 16, .cycle 1,.exposeCycle 1,.cycle 16,
     .cycle 1,.exposeCycle 1,.cycle 16, .cycle 1,.cycle 1,.braid 0 0 0,.cycle 16, .cycle 3,.cancel 0
     0, .braid 0 0 0, .cycle 1,.braid 0 0 0, .cycle 15,.insert 2 .positive,.cycle 2,.cycle 16,.insert
     1 .positive,.cycle 3,.cycle 17,.insert 0 .positive,.cycle 4,.cycle 18,.cycle 17,.exposeCycle
     1,.cycle 20,.cycle 4,.cycle 18,.braid 0 0 0,.cycle 3,.cycle 16,.cancel 0 0,.cycle 3,.cycle
     15,.cancel 0 0,.cycle 2,.cycle 16,.insert 1 .positive,.cycle 3,.cycle 17,.insert 0
     .positive,.cycle 4,.cycle 15,.braid 0 0 0,.cycle 6,.cycle 13,.exposeCycle 1,.cycle 20,.cycle
     8,.cycle 14,.braid 0 0 0,.cycle 7,.cycle 12,.exposeCycle 1,.cycle 20,.cycle 9,.cycle 13,.braid 0
     0 0,.cycle 8,.cycle 11,.exposeCycle 1,.cycle 20,.cycle 10,.cycle 12,.braid 0 0 0,.cycle 9,.cycle
     10,.cancel 0 0,.cycle 9,.cycle 9,.cancel 0 0,.cycle 8,.cycle 10,.insert 1 .positive,.cycle
     9,.cycle 11,.insert 0 .positive,.cycle 10,.cycle 9,.braid 0 0 0,.cycle 12,.cycle 7,.exposeCycle
     1,.cycle 20,.cycle 14,.cycle 8,.braid 0 0 0,.cycle 13,.cycle 6,.braid 0 0 0,.cycle 15,.cycle
     5,.exposeCycle 1,.cycle 20,.cycle 16,.cycle 8,.exposeCycle 1,.cycle 20,.cycle 13,.cycle 6,.braid
     0 0 0,.cycle 15,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 6,.exposeCycle 1,.cycle 20,.cycle
     15,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 4,.braid 0 0 0,.cycle 17,.cycle 2,.cancel
     0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle 2], .trim
     14 false, .fixed 2 [.cycle 1,.cycle 12,.cancel 0 0,.cycle 12,.insert 0 .negative,.cycle 2,.cycle
     13,.insert 1 .negative,.cycle 3,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 3,.cycle 12,.braid 0 0
     0,.cycle 4,.cycle 9,.braid 0 0 0,.cycle 7,.cycle 11,.cancel 0 0,.cycle 3,.cycle 8,.braid 0 0
     0,.cycle 6,.cycle 7,.braid 0 0 0,.cycle 7,.cycle 6,.braid 0 0 0,.cycle 8,.cycle 3,.braid 0 0
     0,.cycle 11,.cycle 5,.cancel 0 0,.cycle 7,.cycle 2,.braid 0 0 0,.cycle 10,.cycle 1,.cancel 0
     0,.cycle 9,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,p 2,p 2,m 1,m 0,m 0,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,m 2,m 1,m 1,p 0,p 0,m 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,m 2,p 1,p 1,m 0,m 0,m 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,m 2,m 1,m 1,p 0,p 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,m 2,p 1,p 1,m 0,m 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 1,p 0,p 0,m 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 2,p 1,m 2,m 1,p 0,p 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,p 1,m 0,m 0,m 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,p 2,p 1,m 0,m 0,p 1,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 1,p 0,p 0,m 1,m 2,m 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 1,m 0,p 1,m 2,m 2,m 1,p 0,p 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,p 2,m 1,m 0,m 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,p 1,m 0,m 0,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 1,p 0,p 0,m 1,m 2,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 1,m 0,m 0,m 1,m 2,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,m 1,p 0,p 0,p 1,m 2,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,p 1,m 0,m 0,p 1,m 2,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,m 1,m 0,m 0,p 1,p 2,p 2,m 1],
    [.flype 10 2 8 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 1,p 2,m 1,p 0,p 0,p 1,m 2,m 2,m 1],
    [.flype 10 2 8 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 2,m 2,m 1,m 1,p 0,p 0,p 1,p 1,p 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle
     2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle
     15,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 3,.exposeCycle 1,.cycle 14, .cycle 1,.exposeCycle
     1,.cycle 14, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle
     12,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle 2], .trim 14 false, .fixed 2 [.cycle 1,.cycle
     12,.cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,p 2,p 2,m 1,m 1,m 0,m 0,m 1,m 1,m 2],
    [.fixed 3 [.cycle 9,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle
     2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16, .cycle
     1,.cancel 0 0, .cycle 14,.exposeCycle 1,.cycle 14, .cycle 4], .flype 0 2 12 false, .fixed 3
     [.cycle 15, .cycle 12,.cycle 2,.insert 2 .negative,.cycle 15, .cycle 3,.exposeCycle 1,.cycle 16,
     .cycle 1,.cancel 0 0, .cycle 10,.cycle 1,.braid 0 0 0,.cycle 14, .braid 0 0 0,.cycle 2], .trim
     14 false, .fixed 2 [.cycle 1,.cycle 12,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,m 1,p 0,p 0,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 2]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,p 1,m 0,m 0,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 2]]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,m 0,m 0,m 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 2]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 1,p 0,p 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 1,m 0,m 0,p 2,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 2,m 1,m 1,m 0,m 0,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 9,.exposeCycle 1,.cycle 12, .cycle
     1,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.cancel 0
     0, .cycle 4,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0
     .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16, .cycle 1,.cancel 0 0,
     .cycle 14,.exposeCycle 1,.cycle 14, .cycle 1,.cycle 1,.braid 0 0 0,.cycle 14, .braid 0 0
     0,.cycle 2], .trim 14 false, .fixed 2 [.cycle 1,.cycle 12,.cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,p 2,m 1,m 1,p 0,p 0,p 1,p 1,m 2,m 2],
    [.fixed 3 [.cycle 3,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cancel
     0 0, .cycle 12,.cycle 1,.braid 0 0 0,.cycle 14, .cycle 1,.cycle 2,.cancel 0 0,.cycle 11, .cycle
     9,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,p 0,p 2,m 1,m 0,p 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,p 0,m 1,m 0,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 6, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,p 1,p 1,p 0,m 2,m 2,p 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,p 1,p 1,p 0,m 2,p 1,m 2,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,p 2,m 1,m 1,p 0,m 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1,
     .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,m 0,m 2,p 1,p 1,m 0,p 2,p 1,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11,
     .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,p 2,m 1,m 0,p 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 0,m 2,m 2,p 1,p 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 0,p 2,p 2,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 0,p 2,m 1,m 1,p 2,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 0,p 2,p 1,p 1,m 2,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings553_1_checked : checkShorteningTable shortenings553_1 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
