import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings562_2 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,p 1,p 1,m 0,m 2,m 1,m 1,p 0,m 1,p 2,m 1],
    [.fixed 3 [.cycle 5,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cancel
     0 0, .cycle 1], .flype 0 1 7 false, .fixed 3 [.cycle 15, .cycle 7,.cycle 4,.insert 2
     .negative,.cycle 13, .cycle 5,.cycle 4,.insert 2 .negative,.cycle 15, .cycle 5,.cycle 2,.insert
     2 .negative,.cycle 19, .cycle 3,.cancel 0 0, .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle
     1,.cycle 18,.cycle 17,.cycle 3,.braid 0 0 0,.cycle 16, .cycle 5,.braid 0 0 0,.cycle
     2,.exposeCycle 1,.cycle 18,.cycle 17,.cycle 3,.braid 0 0 0,.cycle 16, .cycle 5,.braid 0 0
     0,.cycle 2,.cancel 0 0,.cycle 15, .cycle 1,.cancel 0 0, .cycle 3,.braid 0 0 0,.cycle
     2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 12, .cycle 5,.braid 0 0
     0,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 12, .cycle 5,.insert
     2 .negative, .cycle 17,.insert 2 .positive,.cycle 2,.cycle 18,.insert 1 .positive,.cycle
     3,.cycle 19,.insert 0 .positive,.cycle 4,.cycle 20,.cycle 19,.cancel 0 0,.cycle 2,.cycle
     18,.cancel 0 0,.cycle 1,.cycle 17,.cancel 0 0,.cycle 17,.insert 0 .positive,.cycle 2,.cycle
     14,.cancel 0 0,.cycle 3,.cycle 13,.cancel 0 0,.cycle 2,.cycle 12,.cancel 0 0,.cycle 1,.cycle
     12,.insert 0 .positive,.cycle 3,.cycle 9,.exposeCycle 1,.cycle 14,.cycle 6,.cycle 10,.braid 0 0
     0,.cycle 5,.cycle 8,.exposeCycle 1,.cycle 14,.cycle 7,.cycle 9,.braid 0 0 0,.cycle 6,.cycle
     7,.exposeCycle 1,.cycle 14,.cycle 8,.cycle 8,.braid 0 0 0,.cycle 7,.cycle 6,.cancel 0 0,.cycle
     7,.cycle 8,.insert 1 .positive,.cycle 7,.cycle 6,.braid 0 0 0,.cycle 9,.cycle 3,.cancel 0
     0,.cycle 10,.cycle 5,.insert 2 .positive,.cycle 10,.cycle 6,.insert 1 .positive,.cycle 11,.cycle
     7,.insert 0 .positive,.cycle 12,.cycle 4,.exposeCycle 1,.cycle 18,.cycle 15,.cycle 5,.braid 0 0
     0,.cycle 14,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 5,.exposeCycle 1,.cycle 18,.cycle 14,.cycle
     2,.cancel 0 0,.cycle 15,.cycle 1,.cancel 0 0,.cycle 14,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle
     12,.exposeCycle 1,.cycle 12,.cycle 3,.exposeCycle 1,.cycle 12,.cycle 10,.cycle 1,.braid 0 0
     0,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 10,.cycle 3,.braid 0 0 0,.cycle 12,.cycle
     2,.exposeCycle 1,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4], .trim 14 false, .fixed 2 [.cycle
     3,.cycle 10,.cancel 0 0,.cycle 2,.cycle 9,.cancel 0 0,.cycle 1,.cycle 8,.cancel 0 0,.cycle
     8,.insert 0 .negative,.cycle 2,.cycle 9,.insert 1 .negative,.cycle 3,.cycle 10,.cycle 10,.insert
     1 .negative,.cycle 4,.cycle 9,.insert 1 .negative,.cycle 7,.cycle 7,.braid 0 0 0,.cycle 9,.cycle
     6,.braid 0 0 0,.cycle 10,.cycle 5,.braid 0 0 0,.cycle 11,.cycle 2,.braid 0 0 0,.cycle 14,.cycle
     4,.cancel 0 0,.cycle 10,.cycle 3,.cancel 0 0,.cycle 9,.cycle 3,.insert 1 .negative,.cycle
     11,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,p 1,m 0,p 2,m 1,m 1,p 0,m 1,m 2,m 1],
    [.fixed 3 [.cycle 5,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cancel
     0 0, .insert 2 .negative, .cycle 10,.cycle 4,.insert 2 .negative,.cycle 15, .cycle 5,.cycle
     4,.insert 2 .negative,.cycle 17, .cycle 5,.cancel 0 0, .braid 0 0 0,.cycle 2,.cancel 0 0,.cycle
     15, .cycle 6,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 3,.braid 0 0
     0,.cycle 14, .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 3,.braid 0
     0 0,.cycle 14, .cycle 5,.cancel 0 0, .cycle 4,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle
     14,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 12, .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle
     1,.cycle 14,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 12, .cycle 5,.insert 2 .negative, .cycle
     17,.insert 2 .positive,.cycle 2,.cycle 18,.insert 1 .positive,.cycle 3,.cycle 19,.insert 0
     .positive,.cycle 4,.cycle 20,.cycle 19,.cancel 0 0,.cycle 2,.cycle 18,.cancel 0 0,.cycle
     1,.cycle 17,.cancel 0 0,.cycle 17,.insert 0 .positive,.cycle 2,.cycle 14,.cancel 0 0,.cycle
     3,.cycle 13,.cancel 0 0,.cycle 2,.cycle 12,.cancel 0 0,.cycle 1,.cycle 12,.insert 0
     .positive,.cycle 3,.cycle 9,.exposeCycle 1,.cycle 14,.cycle 6,.cycle 10,.braid 0 0 0,.cycle
     5,.cycle 8,.exposeCycle 1,.cycle 14,.cycle 7,.cycle 9,.braid 0 0 0,.cycle 6,.cycle
     7,.exposeCycle 1,.cycle 14,.cycle 8,.cycle 8,.braid 0 0 0,.cycle 7,.cycle 6,.cancel 0 0,.cycle
     7,.cycle 8,.insert 1 .positive,.cycle 7,.cycle 6,.braid 0 0 0,.cycle 9,.cycle 3,.cancel 0
     0,.cycle 10,.cycle 5,.insert 2 .positive,.cycle 10,.cycle 6,.insert 1 .positive,.cycle 11,.cycle
     7,.insert 0 .positive,.cycle 12,.cycle 4,.exposeCycle 1,.cycle 18,.cycle 15,.cycle 5,.braid 0 0
     0,.cycle 14,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 5,.exposeCycle 1,.cycle 18,.cycle 14,.cycle
     2,.cancel 0 0,.cycle 15,.cycle 1,.cancel 0 0,.cycle 14,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle
     12,.exposeCycle 1,.cycle 12,.cycle 3,.exposeCycle 1,.cycle 12,.cycle 10,.cycle 1,.braid 0 0
     0,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 10,.cycle 3,.braid 0 0 0,.cycle 12,.cycle
     2,.exposeCycle 1,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4], .trim 14 false, .fixed 2 [.cycle
     3,.cycle 10,.cancel 0 0,.cycle 2,.cycle 9,.cancel 0 0,.cycle 1,.cycle 8,.cancel 0 0,.cycle
     8,.insert 0 .negative,.cycle 2,.cycle 9,.insert 1 .negative,.cycle 3,.cycle 10,.cycle 10,.insert
     1 .negative,.cycle 4,.cycle 9,.insert 1 .negative,.cycle 7,.cycle 7,.braid 0 0 0,.cycle 9,.cycle
     6,.braid 0 0 0,.cycle 10,.cycle 5,.braid 0 0 0,.cycle 11,.cycle 2,.braid 0 0 0,.cycle 14,.cycle
     4,.cancel 0 0,.cycle 10,.cycle 3,.cancel 0 0,.cycle 9,.cycle 3,.insert 1 .negative,.cycle
     11,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 1,m 0,p 2,m 1,p 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 1,m 0,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 1,m 2,m 1,m 1,p 0,m 1,p 2,p 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11,
     .cancel 0 1]]),
   ([p 0,p 0,p 0,p 0,m 1,m 1,p 2,m 1,m 1,p 0,m 1,m 2,p 1],
    [.exchange 6 11 false, .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 4, .braid
     0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,p 2,m 1,m 0,m 0,m 1,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 1,m 0,m 0,m 1,p 2,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,p 2,p 1,p 1,m 0,m 0,m 1,m 2,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,m 1,m 0,m 0,p 1,p 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 1,m 0,m 0,p 1,p 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,m 1,m 1,m 0,m 0,p 1,m 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 1,m 0,m 0,p 1,m 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 1,m 2,m 1,m 0,m 0,p 1,p 1,p 2,p 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10,
     .cancel 0 2]]),
   ([p 0,p 0,m 1,p 0,m 1,p 2,m 1,m 0,m 0,p 1,p 1,m 2,p 1],
    [.exchange 5 11 false, .fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 0,m 1,m 1,m 2,m 1,m 0,m 0,p 1,p 1,p 2,p 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 9,
     .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 1,p 2,m 1,m 0,m 0,p 1,p 1,m 2,p 1],
    [.exchange 5 11 false, .fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 6, .braid
     0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 1,m 2,p 1,m 0,m 0,m 1,m 1,p 2,m 1],
    [.exchange 5 11 false, .fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 6, .braid
     0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 1,p 2,p 1,m 0,m 0,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 9,
     .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 1,p 0,m 2,p 1,m 0,m 2,m 1,m 1,m 1],
    [.fixed 3 [.cycle 8,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cycle
     2,.insert 0 .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 3,.cycle 2,.insert 1
     .positive,.cycle 17,.braid 0 0 0, .cycle 13,.cycle 1,.braid 0 0 0,.cycle 18, .cycle 1,.cycle
     1,.braid 0 0 0,.cycle 18, .cycle 1,.cycle 2,.cancel 0 0,.cycle 15, .cycle 1,.cancel 0 0, .cycle
     9,.cycle 2,.cancel 0 0,.cycle 11, .cycle 10,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,p 0,p 1,p 1,m 0,m 2,m 1,p 0,m 1,m 1,p 2,m 1],
    [.exchange 6 11 false, .fixed 3 [.cycle 10, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10,
     .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 0,p 1,p 1,m 0,p 2,m 1,p 0,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 10, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .braid 0 0 1, .cycle 2,
     .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 1]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 0,m 2,p 1,m 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,p 0,m 1,m 2,m 1,p 0,m 1,m 1,p 2,p 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11,
     .cancel 0 1]]),
   ([p 0,p 0,m 1,p 0,p 0,m 1,p 2,m 1,p 0,m 1,m 1,m 2,p 1],
    [.exchange 6 11 false, .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,m 1,p 0,p 0,p 1,m 2,m 1,p 0,m 1,m 1,p 2,m 1],
    [.exchange 6 11 false, .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,m 1,p 0,p 0,p 1,p 2,m 1,p 0,m 1,m 1,m 2,m 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11,
     .cancel 0 1]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 1,m 0,p 2,m 1,m 1,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 1,p 0,m 1,p 2,p 1,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 1,p 0,m 1,p 2,p 1,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 1,p 0,m 1,m 2,p 1,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 1,p 0,m 1,m 2,p 1,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 1,m 2,m 1,p 0,m 1,m 1,p 2,p 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11,
     .cancel 0 1]]),
   ([p 0,p 0,p 0,p 0,m 1,m 1,p 2,m 1,p 0,m 1,m 1,m 2,p 1],
    [.exchange 6 11 false, .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 12,
     .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 0,m 0,p 1,p 1,p 2,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 0,m 0,p 1,p 1,m 2,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 0,m 0,m 1,m 1,p 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 2,p 1,m 0,m 0,m 1,m 1,m 2,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,p 2,m 1,p 2,p 1,p 1,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,p 1,m 0,p 2,m 1,p 2,m 1,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 1,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 2,p 1,p 1,p 1,m 2,p 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,p 2,m 1,m 1,m 1,p 2,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 0,m 1,m 1,p 2,p 1,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,p 0,m 1,m 1,m 2,p 1,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
     .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 1,p 0,p 2,m 1,p 2,m 1,m 1,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 1,m 1,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 1,m 1,p 2,m 1,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings562_2_checked : checkShorteningTable shortenings562_2 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
