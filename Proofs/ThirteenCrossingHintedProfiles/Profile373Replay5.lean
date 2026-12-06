import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

def shortenings373_5 : ShorteningTable 3 :=
  [([p 0,p 1,p 0,m 2,p 1,p 1,p 1,m 0,p 2,m 1,m 1,m 1,m 2],
    [.fixed 3 [.cycle 1,.cycle 2,.insert 1 .negative,.cycle 13, .cycle 12,.cycle 2,.insert 1
     .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cycle 2,.insert 1 .positive,.cycle 17,.braid 0 0 0,
     .cycle 1,.cycle 2,.cancel 0 0,.cycle 15,.cycle 1,.cancel 0 0,.cycle 14,.cancel 0 0, .cycle
     5,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle
     3,.cycle 2,.insert 0 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16,.cycle
     4,.insert 0 .positive,.cycle 15,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.cycle 1,.braid 0 0
     0,.cycle 18, .cycle 5,.cancel 0 0, .cycle 17,.insert 2 .positive,.cycle 2,.cycle 18,.insert 1
     .positive,.cycle 3,.cycle 19,.insert 0 .positive,.cycle 4,.cycle 20,.cycle 19,.cancel 0 0,.cycle
     2,.cycle 18,.cancel 0 0,.cycle 1,.cycle 17,.cancel 0 0,.cycle 17,.insert 0 .positive,.cycle
     2,.cycle 14,.braid 0 0 0,.cycle 5,.cycle 13,.exposeCycle 1,.cycle 18,.cycle 6,.cycle
     16,.exposeCycle 1,.cycle 18,.cycle 3,.cycle 14,.braid 0 0 0,.cycle 5,.cycle 12,.braid 0 0
     0,.cycle 7,.cycle 14,.exposeCycle 1,.cycle 18,.cycle 5,.cycle 11,.braid 0 0 0,.cycle 8,.cycle
     10,.exposeCycle 1,.cycle 18,.cycle 9,.cycle 13,.exposeCycle 1,.cycle 18,.cycle 6,.cycle
     11,.braid 0 0 0,.cycle 8,.cycle 9,.braid 0 0 0,.cycle 10,.cycle 11,.exposeCycle 1,.cycle
     18,.cycle 8,.cycle 12,.insert 2 .positive,.cycle 9,.cycle 13,.insert 1 .positive,.cycle
     10,.cycle 11,.exposeCycle 1,.cycle 22,.cycle 12,.cycle 9,.braid 0 0 0,.cycle 14,.cycle 11,.braid
     0 0 0,.cycle 12,.cycle 10,.exposeCycle 1,.cycle 22,.cycle 13,.cycle 7,.braid 0 0 0,.cycle
     16,.cycle 9,.exposeCycle 1,.cycle 22,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 17,.cycle
     8,.exposeCycle 1,.cycle 22,.cycle 15,.cycle 5,.braid 0 0 0,.cycle 18,.cycle 7,.exposeCycle
     1,.cycle 22,.cycle 16,.cycle 4,.cancel 0 0,.cycle 17,.cycle 6,.insert 2 .positive,.cycle
     17,.cycle 7,.insert 1 .positive,.cycle 18,.cycle 8,.insert 0 .positive,.cycle 19,.cycle
     5,.exposeCycle 1,.cycle 26,.cycle 22,.cycle 6,.braid 0 0 0,.cycle 21,.cycle 4,.braid 0 0
     0,.cycle 23,.cycle 6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 3,.braid 0 0 0,.cycle 24,.cycle
     5,.exposeCycle 1,.cycle 26,.cycle 22,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle
     22,.cancel 0 0,.cycle 21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle
     3,.cycle 23,.insert 0 .positive,.cycle 4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 26,.cycle
     4,.cycle 24,.braid 0 0 0,.cycle 3,.cycle 22,.cancel 0 0,.cycle 3,.cycle 21,.cancel 0 0,.cycle
     2,.cycle 22,.insert 1 .positive,.cycle 3,.cycle 23,.insert 0 .positive,.cycle 4,.cycle 21,.braid
     0 0 0,.cycle 6,.cycle 19,.cancel 0 0,.cycle 6,.cycle 18,.cancel 0 0,.cycle 5,.cycle 19,.insert 1
     .positive,.cycle 6,.cycle 20,.insert 0 .positive,.cycle 7,.cycle 18,.braid 0 0 0,.cycle 9,.cycle
     16,.cancel 0 0,.cycle 9,.cycle 15,.cancel 0 0,.cycle 8,.cycle 15,.insert 2 .positive,.cycle
     10,.cycle 16,.insert 1 .positive,.cycle 11,.cycle 14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle
     12,.braid 0 0 0,.cycle 15,.cycle 14,.braid 0 0 0,.cycle 13,.cycle 13,.exposeCycle 1,.cycle
     26,.cycle 14,.cycle 14,.insert 2 .positive,.cycle 15,.cycle 15,.insert 1 .positive,.cycle
     16,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 11,.braid 0 0 0,.cycle 20,.cycle
     13,.braid 0 0 0,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.insert 2
     .positive,.cycle 20,.cycle 14,.insert 1 .positive,.cycle 21,.cycle 12,.exposeCycle 1,.cycle
     34,.cycle 23,.cycle 10,.braid 0 0 0,.cycle 25,.cycle 12,.braid 0 0 0,.cycle 23,.cycle
     11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle 8,.cancel 0 0,.cycle 25,.cycle 7,.cancel 0 0,.cycle
     24,.cycle 6,.cancel 0 0,.cycle 23,.cycle 6,.insert 0 .positive,.cycle 25,.cycle 7,.insert 2
     .positive,.cycle 26,.cycle 8,.insert 1 .positive,.cycle 27,.cycle 6,.exposeCycle 1,.cycle
     34,.cycle 29,.cycle 4,.braid 0 0 0,.cycle 31,.cycle 6,.braid 0 0 0,.cycle 29,.cycle
     5,.exposeCycle 1,.cycle 34,.cycle 30,.cycle 2,.cancel 0 0,.cycle 31,.cycle 1,.cancel 0 0,.cycle
     30,.cancel 0 0, .cycle 6,.cycle 1,.braid 0 0 0,.cycle 28,.exposeCycle 1,.cycle 28,.cycle
     3,.exposeCycle 1,.cycle 28,.cycle 26,.cycle 1,.braid 0 0 0,.cycle 28,.cycle 5,.insert 1
     .positive,.cycle 26,.cycle 3,.braid 0 0 0,.cycle 28,.cycle 2,.exposeCycle 1,.cycle 30,.cycle
     29,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 23,.cycle 7,.exposeCycle 1,.cycle 30,.cycle
     24,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 8,.braid 0 0 0,.cycle 23,.cycle
     12,.insert 1 .positive,.cycle 21,.cycle 10,.braid 0 0 0,.cycle 23,.cycle 9,.exposeCycle 1,.cycle
     32,.cycle 24,.cycle 7,.braid 0 0 0,.cycle 26,.cycle 15,.braid 0 0 0,.cycle 18,.cycle
     14,.exposeCycle 1,.cycle 32,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 32,.cycle 16,.cycle
     15,.braid 0 0 0,.cycle 18,.cycle 19,.insert 1 .positive,.cycle 16,.cycle 17,.braid 0 0 0,.cycle
     18,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 14,.braid 0 0 0,.cycle 21,.cycle
     30,.braid 0 0 0,.cycle 5,.cycle 29,.exposeCycle 1,.cycle 34,.cycle 6,.cycle 32,.exposeCycle
     1,.cycle 34,.cycle 3,.cycle 30,.braid 0 0 0,.cycle 5,.cycle 34,.insert 1 .positive,.cycle
     3,.cycle 32,.braid 0 0 0,.cycle 5,.cycle 31,.exposeCycle 1,.cycle 36,.cycle 6,.cycle 29,.braid 0
     0 0,.cycle 8,.cycle 6,.cancel 0 0,.cycle 29,.cycle 5,.cancel 0 0,.cycle 28,.cycle 4,.cancel 0
     0,.cycle 27,.cycle 7,.cancel 0 0,.cycle 22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 5,.cancel 0
     0,.cycle 20,.cycle 3], .flype 0 3 17 false, .fixed 3 [.cycle 22,.cycle 19,.insert 1
     .positive,.cycle 8,.cycle 20,.insert 0 .positive,.cycle 9,.cycle 21,.insert 1 .negative,.cycle
     10,.cycle 26,.insert 1 .positive,.cycle 7,.cycle 27,.insert 0 .positive,.cycle 8,.cycle
     28,.insert 1 .negative,.cycle 9,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 36,.cycle 35,.cycle
     3,.braid 0 0 0,.cycle 34,.cycle 5,.cancel 0 0,.cycle 30,.cycle 1,.braid 0 0 0,.cycle 34,.cycle
     3,.exposeCycle 1,.cycle 34,.cycle 32,.exposeCycle 1,.cycle 34,.cycle 1,.braid 0 0 0,.cycle
     34,.cycle 13,.braid 0 0 0,.cycle 22,.cycle 15,.exposeCycle 1,.cycle 34,.cycle 20,.cycle
     16,.braid 0 0 0,.cycle 19,.cycle 18,.cancel 0 0,.cycle 15,.cycle 14,.braid 0 0 0,.cycle
     19,.cycle 16,.exposeCycle 1,.cycle 32,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 32,.cycle
     20,.cycle 14,.braid 0 0 0,.cycle 19,.cycle 18,.braid 0 0 0,.cycle 15,.cycle 20,.exposeCycle
     1,.cycle 32,.cycle 13,.cycle 21,.braid 0 0 0,.cycle 12,.cycle 23,.cancel 0 0,.cycle 8,.cycle
     19,.braid 0 0 0,.cycle 12,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 18,.exposeCycle
     1,.cycle 30,.cycle 13,.cycle 19,.braid 0 0 0,.cycle 12,.cycle 23,.braid 0 0 0,.cycle 8,.cycle
     25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 26,.braid 0 0 0,.cycle 5,.cycle 28,.cancel 0
     0,.cycle 1,.cycle 24,.braid 0 0 0,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 28,.cycle 3,.cycle
     23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 5, .cycle 29,.insert 0
     .negative,.cycle 2,.cycle 30,.insert 1 .negative,.cycle 3,.cycle 31,.insert 2 .negative,.cycle
     4,.cycle 32,.cycle 32,.insert 1 .negative,.cycle 5,.cycle 33,.insert 2 .negative,.cycle 6,.cycle
     27,.braid 0 0 0,.cycle 12,.cycle 26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle 29,.exposeCycle
     1,.cycle 38,.cycle 10,.cycle 27,.braid 0 0 0,.cycle 12,.cycle 30,.cancel 0 0,.cycle 7,.cycle
     29,.cancel 0 0,.cycle 6,.cycle 28,.cancel 0 0,.cycle 5,.cycle 28,.insert 2 .negative,.cycle
     7,.cycle 22,.braid 0 0 0,.cycle 13,.cycle 21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle
     24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle 22,.braid 0 0 0,.cycle 13,.cycle 25,.cancel 0
     0,.cycle 8,.cycle 24,.cancel 0 0,.cycle 7,.cycle 23,.cancel 0 0,.cycle 6,.cycle 23,.insert 2
     .negative,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 30,.cycle
     15,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 17,.braid 0 0 0,.cycle 14,.cycle
     20,.cancel 0 0,.cycle 9,.cycle 19,.cancel 0 0,.cycle 8,.cycle 18,.cancel 0 0,.cycle 7,.cycle
     18,.insert 2 .negative,.cycle 9,.cycle 15,.braid 0 0 0,.cycle 12,.cycle 17,.exposeCycle 1,.cycle
     26,.cycle 10,.cycle 12,.braid 0 0 0,.cycle 15,.cycle 14,.cancel 0 0,.cycle 11,.cycle 14,.insert
     2 .negative,.cycle 13,.cycle 9,.braid 0 0 0,.cycle 18,.cycle 11,.cancel 0 0,.cycle 14,.cycle
     11,.insert 2 .negative,.cycle 16,.cycle 8,.cancel 0 0,.cycle 17,.cycle 8,.insert 0
     .negative,.cycle 19,.cycle 9,.insert 1 .negative,.cycle 20,.cycle 10,.insert 2 .negative,.cycle
     21,.cycle 4,.braid 0 0 0,.cycle 27,.cycle 3,.exposeCycle 1,.cycle 30,.cycle 28,.cycle
     6,.exposeCycle 1,.cycle 30,.cycle 25,.cycle 4,.braid 0 0 0,.cycle 27,.cycle 7,.cancel 0 0,.cycle
     22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 5,.cancel 0 0,.cycle 20,.cycle 5,.insert 2
     .negative,.cycle 22,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0
     0,.cycle 21,.insert 0 .negative,.cycle 2,.cycle 22,.insert 1 .negative,.cycle 3,.cycle
     23,.insert 2 .negative,.cycle 4,.cycle 24,.cycle 20,.braid 0 0 0,.cycle 7,.cycle 19,.exposeCycle
     1,.cycle 26,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 20,.braid 0 0 0,.cycle
     7,.cycle 23,.cancel 0 0,.cycle 2,.cycle 22,.cancel 0 0,.cycle 1,.cycle 18,.exposeCycle 1,.cycle
     22,.cycle 5,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 17,.exposeCycle 1,.cycle 22,.cycle 6,.cycle
     18,.braid 0 0 0,.cycle 5,.cycle 16,.exposeCycle 1,.cycle 22,.cycle 7,.cycle 17,.braid 0 0
     0,.cycle 6,.cycle 16,.insert 1 .negative,.cycle 9,.cycle 17,.insert 2 .negative,.cycle 10,.cycle
     14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 15,.braid 0 0 0,.cycle 12,.cycle 13,.braid 0 0
     0,.cycle 14,.cycle 15,.exposeCycle 1,.cycle 26,.cycle 12,.cycle 12,.exposeCycle 1,.cycle
     26,.cycle 15,.cycle 13,.braid 0 0 0,.cycle 14,.cycle 11,.exposeCycle 1,.cycle 26,.cycle
     16,.cycle 12,.braid 0 0 0,.cycle 15,.cycle 10,.braid 0 0 0,.cycle 17,.cycle 12,.exposeCycle
     1,.cycle 26,.cycle 15,.cycle 9,.exposeCycle 1,.cycle 26,.cycle 18,.cycle 10,.braid 0 0 0,.cycle
     17,.cycle 5,.braid 0 0 0,.cycle 22,.cycle 4,.exposeCycle 1,.cycle 26,.cycle 23,.cycle
     7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 5,.braid 0 0 0,.cycle 22,.cycle 8,.cancel 0 0,.cycle
     17,.cycle 7,.cancel 0 0,.cycle 16,.cycle 6,.cancel 0 0,.cycle 15,.cycle 6,.insert 2
     .negative,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle 4,.braid 0 0 0,.cycle
     19,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0, .cycle 16,.cycle
     2,.insert 2 .positive,.cycle 17,.braid 0 0 0, .cycle 1,.cycle 2,.cancel 0 0,.cycle 15, .cycle
     17,.insert 2 .positive,.cycle 2,.cycle 18,.insert 1 .positive,.cycle 3,.cycle 19,.insert 0
     .positive,.cycle 4,.cycle 20,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 21,.exposeCycle 1,.cycle
     22,.cycle 2,.cycle 18,.braid 0 0 0,.cycle 5,.cycle 20,.exposeCycle 1,.cycle 22,.cycle 3,.cycle
     17,.braid 0 0 0,.cycle 6,.cycle 19,.exposeCycle 1,.cycle 22,.cycle 4,.cycle 16,.braid 0 0
     0,.cycle 7,.cycle 18,.exposeCycle 1,.cycle 22,.cycle 5,.cycle 15,.cancel 0 0,.cycle 6,.cycle
     14,.cancel 0 0,.cycle 5,.cycle 13,.cancel 0 0,.cycle 4,.cycle 13,.insert 0 .positive,.cycle
     6,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 9,.exposeCycle 1,.cycle 18,.cycle 10,.cycle
     12,.exposeCycle 1,.cycle 18,.cycle 7,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 8,.braid 0 0
     0,.cycle 11,.cycle 10,.exposeCycle 1,.cycle 18,.cycle 9,.cycle 7,.braid 0 0 0,.cycle 12,.cycle
     6,.exposeCycle 1,.cycle 18,.cycle 13,.cycle 9,.exposeCycle 1,.cycle 18,.cycle 10,.cycle 7,.braid
     0 0 0,.cycle 12,.cycle 5,.braid 0 0 0,.cycle 14,.cycle 7,.exposeCycle 1,.cycle 18,.cycle
     12,.cycle 4,.braid 0 0 0,.cycle 15,.cycle 6,.exposeCycle 1,.cycle 18,.cycle 13,.cycle 7,.insert
     2 .positive,.cycle 14,.cycle 8,.insert 1 .positive,.cycle 15,.cycle 6,.exposeCycle 1,.cycle
     22,.cycle 17,.cycle 4,.braid 0 0 0,.cycle 19,.cycle 6,.braid 0 0 0,.cycle 17,.cycle
     5,.exposeCycle 1,.cycle 22,.cycle 18,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle
     18,.cancel 0 0,.cycle 17,.insert 2 .positive,.cycle 2,.cycle 18,.insert 1 .positive,.cycle
     3,.cycle 19,.insert 0 .positive,.cycle 4,.cycle 20,.cycle 23,.insert 2 .positive,.cycle 2,.cycle
     24,.insert 1 .positive,.cycle 3,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 20,.braid 0 0
     0,.cycle 7,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle
     22,.insert 2 .positive,.cycle 7,.cycle 23,.insert 1 .positive,.cycle 8,.cycle 21,.exposeCycle
     1,.cycle 30,.cycle 10,.cycle 19,.braid 0 0 0,.cycle 12,.cycle 21,.braid 0 0 0,.cycle 10,.cycle
     20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 21,.insert 2 .positive,.cycle 12,.cycle 22,.insert
     1 .positive,.cycle 13,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle 18,.braid 0 0 0,.cycle
     17,.cycle 20,.braid 0 0 0,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle
     20,.insert 2 .positive,.cycle 17,.cycle 21,.insert 1 .positive,.cycle 18,.cycle 19,.exposeCycle
     1,.cycle 38,.cycle 20,.cycle 17,.braid 0 0 0,.cycle 22,.cycle 19,.braid 0 0 0,.cycle 20,.cycle
     18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle
     16,.braid 0 0 0,.cycle 23,.cycle 14,.cancel 0 0,.cycle 23,.cycle 13,.cancel 0 0,.cycle 22,.cycle
     14,.insert 1 .positive,.cycle 23,.cycle 15,.insert 0 .positive,.cycle 24,.cycle 13,.braid 0 0
     0,.cycle 26,.cycle 11,.cancel 0 0,.cycle 26,.cycle 10,.cancel 0 0,.cycle 25,.cycle 11,.insert 1
     .positive,.cycle 26,.cycle 12,.insert 0 .positive,.cycle 27,.cycle 10,.braid 0 0 0,.cycle
     29,.cycle 8,.cancel 0 0,.cycle 29,.cycle 10,.insert 2 .positive,.cycle 29,.cycle 11,.insert 1
     .positive,.cycle 30,.cycle 12,.insert 0 .positive,.cycle 31,.cycle 9,.exposeCycle 1,.cycle
     42,.cycle 34,.cycle 10,.braid 0 0 0,.cycle 33,.cycle 8,.braid 0 0 0,.cycle 35,.cycle
     10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 7,.cancel 0 0,.cycle 34,.cycle 6,.cancel 0 0,.cycle
     33,.cycle 2,.cancel 0 0,.cycle 35,.cycle 1,.cancel 0 0,.cycle 34,.cancel 0 0, .cycle 13,.cycle
     1,.braid 0 0 0,.cycle 32,.exposeCycle 1,.cycle 32,.cycle 3,.exposeCycle 1,.cycle 32,.cycle
     30,.cycle 1,.braid 0 0 0,.cycle 32,.cycle 5,.insert 1 .positive,.cycle 30,.cycle 3,.braid 0 0
     0,.cycle 32,.cycle 2,.exposeCycle 1,.cycle 34,.cycle 33,.braid 0 0 0,.cycle 8,.braid 0 0
     0,.cycle 27,.cycle 7,.exposeCycle 1,.cycle 34,.cycle 28,.cycle 10,.exposeCycle 1,.cycle
     34,.cycle 25,.cycle 8,.braid 0 0 0,.cycle 27,.cycle 12,.insert 1 .positive,.cycle 25,.cycle
     10,.braid 0 0 0,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 36,.cycle 28,.cycle 7,.braid 0 0
     0,.cycle 30,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle
     17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 19,.insert 1
     .positive,.cycle 20,.cycle 17,.braid 0 0 0,.cycle 22,.cycle 16,.exposeCycle 1,.cycle 38,.cycle
     23,.cycle 14,.braid 0 0 0,.cycle 25,.cycle 22,.braid 0 0 0,.cycle 17,.cycle 21,.exposeCycle
     1,.cycle 38,.cycle 18,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 22,.braid 0 0 0,.cycle
     17,.cycle 26,.insert 1 .positive,.cycle 15,.cycle 24,.braid 0 0 0,.cycle 17,.cycle
     23,.exposeCycle 1,.cycle 40,.cycle 18,.cycle 21,.braid 0 0 0,.cycle 20,.cycle 30,.braid 0 0
     0,.cycle 11,.cycle 29,.exposeCycle 1,.cycle 40,.cycle 12,.cycle 32,.exposeCycle 1,.cycle
     40,.cycle 9,.cycle 30,.braid 0 0 0,.cycle 11,.cycle 34,.insert 1 .positive,.cycle 9,.cycle
     32,.braid 0 0 0,.cycle 11,.cycle 31,.exposeCycle 1,.cycle 42,.cycle 12,.cycle 29,.braid 0 0
     0,.cycle 14,.cycle 6,.cancel 0 0,.cycle 35,.cycle 5,.cancel 0 0,.cycle 34,.cycle 4,.cancel 0
     0,.cycle 33,.cycle 7,.cancel 0 0,.cycle 28,.cycle 6,.cancel 0 0,.cycle 27,.cycle 5,.cancel 0
     0,.cycle 26,.cycle 8,.cancel 0 0,.cycle 21,.cycle 7,.cancel 0 0,.cycle 20,.cycle 6,.cancel 0
     0,.cycle 19,.cycle 3], .flype 0 4 11 false, .fixed 3 [.cycle 22,.cycle 12,.insert 1
     .positive,.cycle 15,.cycle 13,.insert 0 .positive,.cycle 16,.cycle 14,.insert 1 .negative,.cycle
     17,.cycle 19,.insert 1 .positive,.cycle 14,.cycle 20,.insert 0 .positive,.cycle 15,.cycle
     21,.insert 1 .negative,.cycle 16,.cycle 26,.insert 1 .positive,.cycle 13,.cycle 27,.insert 0
     .positive,.cycle 14,.cycle 28,.insert 1 .negative,.cycle 15,.braid 0 0 0,.cycle 2,.exposeCycle
     1,.cycle 42,.cycle 41,.cycle 3,.braid 0 0 0,.cycle 40,.cycle 5,.cancel 0 0,.cycle 36,.cycle
     1,.braid 0 0 0,.cycle 40,.cycle 3,.exposeCycle 1,.cycle 40,.cycle 38,.exposeCycle 1,.cycle
     40,.cycle 1,.braid 0 0 0,.cycle 40,.cycle 6,.braid 0 0 0,.cycle 35,.cycle 8,.exposeCycle
     1,.cycle 40,.cycle 33,.cycle 9,.braid 0 0 0,.cycle 32,.cycle 11,.cancel 0 0,.cycle 28,.cycle
     7,.braid 0 0 0,.cycle 32,.cycle 9,.exposeCycle 1,.cycle 38,.cycle 30,.cycle 6,.exposeCycle
     1,.cycle 38,.cycle 33,.cycle 7,.braid 0 0 0,.cycle 32,.cycle 11,.braid 0 0 0,.cycle 28,.cycle
     13,.exposeCycle 1,.cycle 38,.cycle 26,.cycle 14,.braid 0 0 0,.cycle 25,.cycle 16,.cancel 0
     0,.cycle 21,.cycle 12,.braid 0 0 0,.cycle 25,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle
     11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle 12,.braid 0 0 0,.cycle 25,.cycle 16,.braid 0 0
     0,.cycle 21,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 19,.braid 0 0 0,.cycle 18,.cycle
     21,.cancel 0 0,.cycle 14,.cycle 17,.braid 0 0 0,.cycle 18,.cycle 19,.exposeCycle 1,.cycle
     34,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 17,.braid 0 0 0,.cycle
     18,.cycle 21,.braid 0 0 0,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle
     24,.braid 0 0 0,.cycle 11,.cycle 26,.cancel 0 0,.cycle 7,.cycle 22,.braid 0 0 0,.cycle 11,.cycle
     24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle 21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle
     22,.braid 0 0 0,.cycle 11, .cycle 33,.insert 0 .negative,.cycle 2,.cycle 34,.insert 1
     .negative,.cycle 3,.cycle 35,.insert 2 .negative,.cycle 4,.cycle 36,.cycle 35,.braid 0 0
     0,.cycle 4,.cycle 37,.exposeCycle 1,.cycle 38,.cycle 2,.cycle 32,.braid 0 0 0,.cycle 7,.cycle
     34,.cancel 0 0,.cycle 3,.cycle 34,.insert 2 .negative,.cycle 5,.cycle 29,.braid 0 0 0,.cycle
     10,.cycle 31,.cancel 0 0,.cycle 6,.cycle 31,.insert 2 .negative,.cycle 8,.cycle 25,.braid 0 0
     0,.cycle 14,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 27,.exposeCycle 1,.cycle
     38,.cycle 12,.cycle 25,.braid 0 0 0,.cycle 14,.cycle 28,.cancel 0 0,.cycle 9,.cycle 27,.cancel 0
     0,.cycle 8,.cycle 26,.cancel 0 0,.cycle 7,.cycle 26,.insert 2 .negative,.cycle 9,.cycle
     20,.braid 0 0 0,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 22,.exposeCycle
     1,.cycle 34,.cycle 13,.cycle 20,.braid 0 0 0,.cycle 15,.cycle 23,.cancel 0 0,.cycle 10,.cycle
     22,.cancel 0 0,.cycle 9,.cycle 21,.cancel 0 0,.cycle 8,.cycle 21,.insert 2 .negative,.cycle
     10,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle
     17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 18,.cancel 0
     0,.cycle 11,.cycle 17,.cancel 0 0,.cycle 10,.cycle 16,.cancel 0 0,.cycle 9,.cycle 16,.insert 2
     .negative,.cycle 11,.cycle 10,.braid 0 0 0,.cycle 17,.cycle 9,.exposeCycle 1,.cycle 26,.cycle
     18,.cycle 12,.exposeCycle 1,.cycle 26,.cycle 15,.cycle 10,.braid 0 0 0,.cycle 17,.cycle
     13,.cancel 0 0,.cycle 12,.cycle 12,.cancel 0 0,.cycle 11,.cycle 11,.cancel 0 0,.cycle 10,.cycle
     11,.insert 2 .negative,.cycle 12,.cycle 8,.cancel 0 0,.cycle 13,.cycle 8,.insert 0
     .negative,.cycle 15,.cycle 9,.insert 1 .negative,.cycle 16,.cycle 10,.insert 2 .negative,.cycle
     17,.cycle 4,.braid 0 0 0,.cycle 23,.cycle 3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle
     6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 4,.braid 0 0 0,.cycle 23,.cycle 7,.cancel 0 0,.cycle
     18,.cycle 6,.cancel 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle
     18,.cancel 0 0,.cycle 17,.insert 0 .negative,.cycle 2,.cycle 18,.insert 1 .negative,.cycle
     3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle 20,.cycle 20,.insert 1 .negative,.cycle 5,.cycle
     21,.insert 2 .negative,.cycle 6,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.braid 0 0
     0,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
     16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 15,.exposeCycle
     1,.cycle 26,.cycle 12,.cycle 16,.braid 0 0 0,.cycle 11,.cycle 14,.braid 0 0 0,.cycle 13,.cycle
     16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle
     14,.braid 0 0 0,.cycle 13,.cycle 12,.exposeCycle 1,.cycle 26,.cycle 15,.cycle 13,.braid 0 0
     0,.cycle 14,.cycle 11,.exposeCycle 1,.cycle 26,.cycle 16,.cycle 12,.braid 0 0 0,.cycle 15,.cycle
     10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 11,.braid 0 0 0,.cycle 16,.cycle 9,.exposeCycle
     1,.cycle 26,.cycle 18,.cycle 10,.braid 0 0 0,.cycle 17,.cycle 5,.braid 0 0 0,.cycle 22,.cycle
     4,.exposeCycle 1,.cycle 26,.cycle 23,.cycle 7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 5,.braid
     0 0 0,.cycle 22,.cycle 8,.cancel 0 0,.cycle 17,.cycle 7,.cancel 0 0,.cycle 16,.cycle 6,.cancel 0
     0,.cycle 15,.cycle 6,.insert 2 .negative,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 22,.cycle
     20,.cycle 4,.braid 0 0 0,.cycle 19,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle
     18,.cancel 0 0, .cycle 2,.insert 1 .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cancel 0 0,
     .cycle 9,.cycle 4,.cancel 0 0,.cycle 11,.cycle 3,.cancel 0 0,.cycle 10,.cycle 2,.exposeCycle
     1,.cycle 12,.cycle 11, .braid 0 0 0,.cycle 2], .trim 12 false, .fixed 2 [.cycle 1,.cycle
     10,.cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortenings373_5_checked : checkDetectionReplayTable shortenings373_5 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
