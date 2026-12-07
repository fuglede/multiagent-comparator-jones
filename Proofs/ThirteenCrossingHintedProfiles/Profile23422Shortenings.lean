import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path23422_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle
   2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16, .cycle
   1,.exposeCycle 1,.cycle 16, .cycle 1,.cycle 2,.insert 1 .positive,.cycle 17,.braid 0 0 0, .cycle
   3,.cancel 0 0, .cycle 2,.insert 4 .negative,.cycle 17, .cycle 14,.cycle 2,.insert 4
   .negative,.cycle 19, .cycle 4,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle
   1,.exposeCycle 1,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 20,.cycle 3,.exposeCycle 1,.cycle
   20,.cycle 18,.cycle 4,.exposeCycle 1,.cycle 20,.cycle 17,.cycle 6,.insert 2 .positive,.cycle
   17,.cycle 7,.insert 1 .positive,.cycle 18,.cycle 5,.braid 0 0 0,.cycle 20,.cycle 4,.exposeCycle
   1,.cycle 24,.cycle 21,.cycle 5,.exposeCycle 1,.cycle 24,.cycle 20,.cycle 2,.braid 0 0 0,.cycle
   23,.cycle 4,.exposeCycle 1,.cycle 24,.cycle 21,.cycle 1,.exposeCycle 1,.cycle 24,.cycle
   24,.cycle 2,.braid 0 0 0,.cycle 23, .cycle 18,.cycle 2,.exposeCycle 1,.cycle 24,.cycle 23,.cycle
   1,.exposeCycle 1,.cycle 24,.cycle 24,.exposeCycle 1,.cycle 24,.cycle 1,.insert 3
   .negative,.cycle 26,.cycle 2,.insert 4 .negative,.cycle 27, .cycle 3,.cycle 2,.braid 0 0
   0,.cycle 27,.cycle 1,.exposeCycle 1,.cycle 28,.cycle 28,.exposeCycle 1,.cycle 28,.cycle
   4,.exposeCycle 1,.cycle 28,.cycle 25,.cycle 2,.braid 0 0 0,.cycle 27,.cycle 1,.exposeCycle
   1,.cycle 28,.cycle 28,.cycle 6,.cancel 0 0,.cycle 21,.cycle 6,.insert 4 .positive,.cycle
   23,.cycle 7,.insert 3 .positive,.cycle 24,.cycle 8,.insert 2 .positive,.cycle 25,.cycle
   5,.exposeCycle 1,.cycle 32,.cycle 28,.cycle 6,.exposeCycle 1,.cycle 32,.cycle 27,.cycle
   4,.exposeCycle 1,.cycle 32,.cycle 29,.cycle 2,.braid 0 0 0,.cycle 31,.cycle 4,.braid 0 0
   0,.cycle 29,.cycle 6,.braid 0 0 0,.cycle 27,.cycle 5,.exposeCycle 1,.cycle 32,.cycle 28,.cycle
   3,.exposeCycle 1,.cycle 32,.cycle 30,.cycle 4,.exposeCycle 1,.cycle 32,.cycle 29,.cycle 1,.braid
   0 0 0,.cycle 32,.cycle 3,.exposeCycle 1,.cycle 32,.cycle 30,.exposeCycle 1,.cycle 32,.cycle
   1,.braid 0 0 0,.cycle 32, .cycle 5,.cycle 6,.cancel 0 0,.cycle 25,.cycle 5,.cancel 0 0,.cycle
   24,.cycle 4,.cancel 0 0,.cycle 23,.cycle 3,.cancel 0 0,.cycle 22,.cycle 2,.cancel 0 0,.cycle
   21,.cycle 1,.cancel 0 0,.cycle 20,.cancel 0 0, .cycle 3,.exposeCycle 1,.cycle 18, .cycle
   1,.exposeCycle 1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle
   18, .cycle 1,.exposeCycle 1,.cycle 18,.cycle 1,.exposeCycle 1,.cycle 18,.cycle 18,.cycle
   2,.exposeCycle 1,.cycle 18,.cycle 17, .cycle 3,.cycle 1,.braid 0 0 0,.cycle 18, .braid 0 0
   0,.cycle 2], .trim 18 false, .fixed 4 [.cycle 1,.cycle 16,.cancel 0 0], .fixed 4 [.cycle
   1,.cycle 1,.braid 0 0 0,.cycle 15,.exposeCycle 1,.cycle 15,.cycle 3,.exposeCycle 1,.cycle
   15,.cycle 13,.cycle 1,.braid 0 0 0,.cycle 15,.cycle 3,.braid 0 0 0,.cycle 13,.cycle 5,.cancel 0
   0,.cycle 9,.cycle 4,.cancel 0 0,.cycle 8,.cycle 2,.exposeCycle 1,.cycle 11,.cycle 10,.braid 0 0
   0]]

private def path23422_1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.insert 2 .positive, .cycle 11,.exposeCycle 1,.cycle 14, .cycle 1,.cycle
   2,.insert 2 .positive,.cycle 15, .cycle 3,.exposeCycle 1,.cycle 16, .cycle 1,.cancel 0 0, .cycle
   3,.exposeCycle 1,.cycle 14, .cycle 3,.cycle 2,.insert 2 .negative,.cycle 15,.braid 0 0 0, .cycle
   16,.exposeCycle 1,.cycle 16, .cycle 16,.cycle 2,.insert 2 .negative,.cycle 17,.braid 0 0 0,
   .cycle 19,.insert 0 .positive,.cycle 2,.cycle 20,.insert 1 .positive,.cycle 3,.cycle 21,.insert
   2 .positive,.cycle 4,.cycle 22,.insert 3 .positive,.cycle 5,.cycle 23,.insert 4 .positive,.cycle
   6,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle 24,.exposeCycle 1,.cycle
   28,.cycle 5,.cycle 25,.exposeCycle 1,.cycle 28,.cycle 4,.cycle 26,.braid 0 0 0,.cycle 3,.cycle
   22,.exposeCycle 1,.cycle 28,.cycle 7,.cycle 23,.braid 0 0 0,.cycle 6,.cycle 21,.braid 0 0
   0,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 28,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 28,.cycle
   4,.cycle 26,.exposeCycle 1,.cycle 28,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle
   24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle 25,.exposeCycle 1,.cycle 28,.cycle 4,.cycle
   21,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle 24,.exposeCycle
   1,.cycle 28,.cycle 5,.cycle 20,.insert 1 .positive,.cycle 11,.cycle 21,.insert 2
   .positive,.cycle 12,.cycle 22,.insert 3 .positive,.cycle 13,.cycle 23,.insert 4 .positive,.cycle
   14,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 19,.braid 0 0 0,.cycle 18,.cycle
   17,.braid 0 0 0,.cycle 20,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 21,.exposeCycle
   1,.cycle 36,.cycle 16,.cycle 22,.exposeCycle 1,.cycle 36,.cycle 15,.cycle 19,.exposeCycle
   1,.cycle 36,.cycle 18,.cycle 20,.exposeCycle 1,.cycle 36,.cycle 17,.cycle 21,.exposeCycle
   1,.cycle 36,.cycle 16,.cycle 17,.braid 0 0 0,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 36,.cycle
   18,.cycle 20,.exposeCycle 1,.cycle 36,.cycle 17,.cycle 16,.insert 1 .positive,.cycle 23,.cycle
   17,.insert 2 .positive,.cycle 24,.cycle 18,.insert 3 .positive,.cycle 25,.cycle 19,.insert 4
   .positive,.cycle 26,.cycle 14,.exposeCycle 1,.cycle 44,.cycle 31,.cycle 15,.exposeCycle 1,.cycle
   44,.cycle 30,.cycle 16,.braid 0 0 0,.cycle 29,.cycle 18,.exposeCycle 1,.cycle 44,.cycle
   27,.cycle 13,.exposeCycle 1,.cycle 44,.cycle 32,.cycle 14,.exposeCycle 1,.cycle 44,.cycle
   31,.cycle 15,.exposeCycle 1,.cycle 44,.cycle 30,.cycle 16,.braid 0 0 0,.cycle 29,.cycle
   12,.exposeCycle 1,.cycle 44,.cycle 33,.cycle 13,.braid 0 0 0,.cycle 32,.cycle 11,.braid 0 0
   0,.cycle 34,.cycle 10,.exposeCycle 1,.cycle 44,.cycle 35,.cycle 15,.exposeCycle 1,.cycle
   44,.cycle 30,.cycle 16,.exposeCycle 1,.cycle 44,.cycle 29,.cycle 13,.exposeCycle 1,.cycle
   44,.cycle 32,.cycle 14,.exposeCycle 1,.cycle 44,.cycle 31,.cycle 15,.exposeCycle 1,.cycle
   44,.cycle 30,.cycle 11,.braid 0 0 0,.cycle 34,.cycle 13,.exposeCycle 1,.cycle 44,.cycle
   32,.cycle 14,.exposeCycle 1,.cycle 44,.cycle 31,.cycle 9,.exposeCycle 1,.cycle 44,.cycle
   36,.cycle 10,.exposeCycle 1,.cycle 44,.cycle 35,.cycle 11,.braid 0 0 0,.cycle 34,.cycle
   13,.exposeCycle 1,.cycle 44,.cycle 32,.cycle 8,.exposeCycle 1,.cycle 44,.cycle 37,.cycle
   9,.braid 0 0 0,.cycle 36,.cycle 7,.braid 0 0 0,.cycle 38,.cycle 6,.exposeCycle 1,.cycle
   44,.cycle 39,.cycle 11,.exposeCycle 1,.cycle 44,.cycle 34,.cycle 12,.exposeCycle 1,.cycle
   44,.cycle 33,.cycle 9,.exposeCycle 1,.cycle 44,.cycle 36,.cycle 10,.exposeCycle 1,.cycle
   44,.cycle 35,.cycle 11,.exposeCycle 1,.cycle 44,.cycle 34,.cycle 7,.braid 0 0 0,.cycle 38,.cycle
   9,.exposeCycle 1,.cycle 44,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 44,.cycle 35,.cycle
   5,.braid 0 0 0,.cycle 40,.cycle 7,.exposeCycle 1,.cycle 44,.cycle 38,.cycle 8,.exposeCycle
   1,.cycle 44,.cycle 37,.cycle 9,.exposeCycle 1,.cycle 44,.cycle 36,.cycle 4,.cancel 0 0,.cycle
   39,.cycle 3,.cancel 0 0,.cycle 38,.cycle 2,.cancel 0 0,.cycle 37,.cycle 1,.cancel 0 0,.cycle
   36,.cancel 0 0,.cycle 35,.insert 0 .positive,.cycle 2,.cycle 36,.insert 1 .positive,.cycle
   3,.cycle 37,.insert 2 .positive,.cycle 4,.cycle 38,.insert 3 .positive,.cycle 5,.cycle
   39,.insert 4 .positive,.cycle 6,.cycle 40,.cycle 39,.exposeCycle 1,.cycle 44,.cycle 6,.cycle
   40,.exposeCycle 1,.cycle 44,.cycle 5,.cycle 41,.braid 0 0 0,.cycle 4,.cycle 43,.exposeCycle
   1,.cycle 44,.cycle 2,.cycle 36,.braid 0 0 0,.cycle 9,.cycle 38,.cancel 0 0,.cycle 5,.cycle
   37,.cancel 0 0,.cycle 4,.cycle 37,.insert 1 .positive,.cycle 6,.cycle 38,.insert 2
   .positive,.cycle 7,.cycle 39,.insert 3 .positive,.cycle 8,.cycle 40,.insert 4 .positive,.cycle
   9,.cycle 30,.braid 0 0 0,.cycle 19,.cycle 29,.exposeCycle 1,.cycle 48,.cycle 20,.cycle
   28,.exposeCycle 1,.cycle 48,.cycle 21,.cycle 27,.exposeCycle 1,.cycle 48,.cycle 22,.cycle
   32,.exposeCycle 1,.cycle 48,.cycle 17,.cycle 30,.braid 0 0 0,.cycle 19,.cycle 29,.exposeCycle
   1,.cycle 48,.cycle 20,.cycle 28,.exposeCycle 1,.cycle 48,.cycle 21,.cycle 33,.exposeCycle
   1,.cycle 48,.cycle 16,.cycle 32,.exposeCycle 1,.cycle 48,.cycle 17,.cycle 30,.braid 0 0 0,.cycle
   19,.cycle 29,.exposeCycle 1,.cycle 48,.cycle 20,.cycle 34,.exposeCycle 1,.cycle 48,.cycle
   15,.cycle 33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle 32,.exposeCycle 1,.cycle 48,.cycle
   17,.cycle 30,.braid 0 0 0,.cycle 19,.cycle 35,.cancel 0 0,.cycle 12,.cycle 34,.cancel 0 0,.cycle
   11,.cycle 33,.cancel 0 0,.cycle 10,.cycle 32,.cancel 0 0,.cycle 9,.cycle 24,.braid 0 0 0,.cycle
   17,.cycle 26,.cancel 0 0,.cycle 13,.cycle 25,.cancel 0 0,.cycle 12,.cycle 25,.insert 1
   .positive,.cycle 14,.cycle 26,.insert 2 .positive,.cycle 15,.cycle 27,.insert 3 .positive,.cycle
   16,.cycle 28,.insert 4 .positive,.cycle 17,.cycle 18,.braid 0 0 0,.cycle 27,.cycle
   17,.exposeCycle 1,.cycle 44,.cycle 28,.cycle 16,.exposeCycle 1,.cycle 44,.cycle 29,.cycle
   15,.exposeCycle 1,.cycle 44,.cycle 30,.cycle 20,.exposeCycle 1,.cycle 44,.cycle 25,.cycle
   18,.braid 0 0 0,.cycle 27,.cycle 17,.exposeCycle 1,.cycle 44,.cycle 28,.cycle 16,.exposeCycle
   1,.cycle 44,.cycle 29,.cycle 21,.exposeCycle 1,.cycle 44,.cycle 24,.cycle 20,.exposeCycle
   1,.cycle 44,.cycle 25,.cycle 18,.braid 0 0 0,.cycle 27,.cycle 17,.exposeCycle 1,.cycle 44,.cycle
   28,.cycle 22,.exposeCycle 1,.cycle 44,.cycle 23,.cycle 21,.exposeCycle 1,.cycle 44,.cycle
   24,.cycle 20,.exposeCycle 1,.cycle 44,.cycle 25,.cycle 18,.braid 0 0 0,.cycle 27,.cycle
   23,.cancel 0 0,.cycle 20,.cycle 22,.cancel 0 0,.cycle 19,.cycle 21,.cancel 0 0,.cycle 18,.cycle
   20,.cancel 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 15,.braid 0 0
   0,.cycle 22,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 18,.exposeCycle 1,.cycle
   36,.cycle 19,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle 14,.exposeCycle 1,.cycle
   36,.cycle 23,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 17,.exposeCycle 1,.cycle 36,.cycle
   20,.cycle 10,.braid 0 0 0,.cycle 27,.cycle 12,.cancel 0 0,.cycle 23,.cycle 12,.insert 2
   .positive,.cycle 25,.cycle 13,.insert 3 .positive,.cycle 26,.cycle 14,.insert 4 .positive,.cycle
   27,.cycle 9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle 10,.braid 0 0 0,.cycle 31,.cycle
   12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle 13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle
   6,.braid 0 0 0,.cycle 35,.cycle 8,.cancel 0 0,.cycle 31,.cycle 8,.insert 2 .positive,.cycle
   33,.cycle 9,.insert 3 .positive,.cycle 34,.cycle 10,.insert 4 .positive,.cycle 35,.cycle
   5,.cancel 0 0,.cycle 38,.cycle 5,.insert 0 .positive,.cycle 40,.cycle 6,.insert 1
   .positive,.cycle 41,.cycle 7,.insert 2 .positive,.cycle 42,.cycle 8,.insert 3 .positive,.cycle
   43,.cycle 9,.insert 4 .positive,.cycle 44,.cycle 4,.cancel 0 0,.cycle 47,.cycle 3,.cancel 0
   0,.cycle 46,.cycle 2,.cancel 0 0,.cycle 45,.cycle 1,.cancel 0 0,.cycle 44,.cancel 0 0,.cycle 5],
   .trim 42 true, .fixed 4 [.cycle 4,.cycle 37,.cancel 0 0,.cycle 3,.cycle 36,.cancel 0 0,.cycle
   2,.cycle 35,.cancel 0 0,.cycle 1,.cycle 34,.cancel 0 0,.cycle 34,.insert 3 .negative,.cycle
   2,.cycle 35,.insert 2 .negative,.cycle 3,.cycle 36,.insert 1 .negative,.cycle 4,.cycle
   37,.insert 0 .negative,.cycle 5,.cycle 38,.cycle 37,.exposeCycle 1,.cycle 41,.cycle 5,.cycle
   38,.braid 0 0 0,.cycle 4,.cycle 40,.exposeCycle 1,.cycle 41,.cycle 2,.cycle 36,.cancel 0
   0,.cycle 4,.cycle 35,.cancel 0 0,.cycle 3,.cycle 34,.cancel 0 0,.cycle 2,.cycle 29,.cancel 0
   0,.cycle 5,.cycle 32,.insert 3 .negative,.cycle 4,.cycle 33,.insert 2 .negative,.cycle 5,.cycle
   34,.insert 1 .negative,.cycle 6,.cycle 35,.insert 0 .negative,.cycle 7,.cycle 31,.exposeCycle
   1,.cycle 41,.cycle 11,.cycle 32,.exposeCycle 1,.cycle 41,.cycle 10,.cycle 33,.braid 0 0 0,.cycle
   9,.cycle 30,.exposeCycle 1,.cycle 41,.cycle 12,.cycle 31,.braid 0 0 0,.cycle 11,.cycle
   33,.exposeCycle 1,.cycle 41,.cycle 9,.cycle 29,.braid 0 0 0,.cycle 13,.cycle 31,.exposeCycle
   1,.cycle 41,.cycle 11,.cycle 32,.exposeCycle 1,.cycle 41,.cycle 10,.cycle 28,.cancel 0 0,.cycle
   12,.cycle 27,.cancel 0 0,.cycle 11,.cycle 26,.cancel 0 0,.cycle 10,.cycle 21,.cancel 0 0,.cycle
   13,.cycle 24,.insert 3 .negative,.cycle 12,.cycle 25,.insert 2 .negative,.cycle 13,.cycle
   26,.insert 1 .negative,.cycle 14,.cycle 27,.insert 0 .negative,.cycle 15,.cycle 23,.exposeCycle
   1,.cycle 41,.cycle 19,.cycle 24,.exposeCycle 1,.cycle 41,.cycle 18,.cycle 25,.braid 0 0 0,.cycle
   17,.cycle 22,.exposeCycle 1,.cycle 41,.cycle 20,.cycle 23,.braid 0 0 0,.cycle 19,.cycle
   25,.exposeCycle 1,.cycle 41,.cycle 17,.cycle 21,.braid 0 0 0,.cycle 21,.cycle 23,.exposeCycle
   1,.cycle 41,.cycle 19,.cycle 24,.exposeCycle 1,.cycle 41,.cycle 18,.cycle 20,.exposeCycle
   1,.cycle 41,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 41,.cycle 21,.cycle 22,.braid 0 0 0,.cycle
   20,.cycle 19,.exposeCycle 1,.cycle 41,.cycle 23,.cycle 20,.braid 0 0 0,.cycle 22,.cycle
   22,.exposeCycle 1,.cycle 41,.cycle 20,.cycle 18,.cancel 0 0,.cycle 22,.cycle 17,.cancel 0
   0,.cycle 21,.cycle 16,.cancel 0 0,.cycle 20,.cycle 15,.cancel 0 0,.cycle 19,.cycle 15,.insert 0
   .negative,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 35,.cycle 25,.cycle 12,.exposeCycle 1,.cycle
   35,.cycle 24,.cycle 13,.braid 0 0 0,.cycle 23,.cycle 10,.cancel 0 0,.cycle 24,.cycle 9,.cancel 0
   0,.cycle 23,.cycle 8,.cancel 0 0,.cycle 22,.cycle 7,.cancel 0 0,.cycle 21,.cycle 7,.insert 0
   .negative,.cycle 23,.cycle 3,.cancel 0 0,.cycle 25,.cycle 2,.cancel 0 0,.cycle 24,.cycle
   1,.cancel 0 0,.cycle 23,.cancel 0 0,.cycle 22,.insert 3 .negative,.cycle 2,.cycle 23,.insert 2
   .negative,.cycle 3,.cycle 24,.insert 1 .negative,.cycle 4,.cycle 25,.insert 0 .negative,.cycle
   5,.cycle 26,.cycle 25,.braid 0 0 0,.cycle 5,.cycle 27,.exposeCycle 1,.cycle 29,.cycle 3,.cycle
   28,.exposeCycle 1,.cycle 29,.cycle 2,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle
   25,.exposeCycle 1,.cycle 29,.cycle 5,.cycle 26,.braid 0 0 0,.cycle 4,.cycle 23,.cancel 0
   0,.cycle 5,.cycle 22,.cancel 0 0,.cycle 4,.cycle 21,.cancel 0 0,.cycle 3,.cycle 20,.cancel 0
   0,.cycle 2,.cycle 20,.insert 0 .negative,.cycle 4,.cycle 16,.exposeCycle 1,.cycle 23,.cycle
   8,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,.cycle 18,.braid 0 0 0,.cycle 6,.cycle 15,.cancel
   0 0,.cycle 7,.cycle 14,.cancel 0 0,.cycle 6,.cycle 13,.cancel 0 0,.cycle 5,.cycle 12,.cancel 0
   0,.cycle 4,.cycle 12,.insert 0 .negative,.cycle 6,.cycle 8,.exposeCycle 1,.cycle 17,.cycle
   10,.cycle 9,.braid 0 0 0,.cycle 9,.cycle 11,.exposeCycle 1,.cycle 17,.cycle 7,.cycle 7,.braid 0
   0 0,.cycle 11,.cycle 9,.exposeCycle 1,.cycle 17,.cycle 9,.cycle 10,.exposeCycle 1,.cycle
   17,.cycle 8,.cycle 6,.exposeCycle 1,.cycle 17,.cycle 12,.cycle 7,.exposeCycle 1,.cycle 17,.cycle
   11,.cycle 8,.braid 0 0 0,.cycle 10,.cycle 5,.exposeCycle 1,.cycle 17,.cycle 13,.cycle 6,.braid 0
   0 0,.cycle 12,.cycle 8,.exposeCycle 1,.cycle 17,.cycle 10,.cycle 4,.exposeCycle 1,.cycle
   17,.cycle 14,.cycle 5,.exposeCycle 1,.cycle 17,.cycle 13,.cycle 6,.braid 0 0 0,.cycle 12,.cycle
   3,.cancel 0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0
   0]]

private def path23422_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cycle
   2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16, .cycle 1,.cycle
   2,.insert 1 .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 2,.insert 4
   .negative,.cycle 17, .cycle 4,.exposeCycle 1,.cycle 18, .cycle 8,.insert 3 .negative, .cycle
   1,.cycle 1,.braid 0 0 0,.cycle 20,.exposeCycle 1,.cycle 20,.cycle 3,.exposeCycle 1,.cycle
   20,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.braid 0 0 0,.cycle 18,.cycle 5,.cancel 0
   0,.cycle 14,.cycle 4,.cancel 0 0,.cycle 13,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.braid 0
   0 0, .cycle 3,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 2], .flype 0 2 13 false,
   .fixed 5 [.cycle 15, .cycle 13,.cycle 2,.insert 4 .negative,.cycle 15, .cycle 3,.cancel 0 0,
   .cycle 8,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 1,.exposeCycle 1,.cycle 14,.cycle
   14,.exposeCycle 1,.cycle 14, .cycle 14,.cycle 2,.insert 3 .positive,.cycle 15,.braid 0 0 0,
   .cycle 17,.insert 4 .positive,.cycle 2,.cycle 18,.insert 3 .positive,.cycle 3,.cycle 19,.insert
   2 .positive,.cycle 4,.cycle 20,.insert 1 .positive,.cycle 5,.cycle 21,.insert 0 .positive,.cycle
   6,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 20,.exposeCycle 1,.cycle
   26,.cycle 7,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 22,.braid 0 0 0,.cycle 5,.cycle
   21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle
   25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle
   1,.cycle 26,.cycle 3,.cycle 20,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle 1,.cycle 26,.cycle
   5,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle
   19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle
   21,.braid 0 0 0,.cycle 6,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle 18,.exposeCycle
   1,.cycle 26,.cycle 9,.cycle 19,.braid 0 0 0,.cycle 8,.cycle 21,.exposeCycle 1,.cycle 26,.cycle
   6,.cycle 16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 26,.cycle
   10,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.braid 0 0 0,.cycle 8,.cycle
   15,.exposeCycle 1,.cycle 26,.cycle 12,.cycle 16,.braid 0 0 0,.cycle 11,.cycle 18,.exposeCycle
   1,.cycle 26,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 14,.cancel 0 0,.cycle
   11,.cycle 18,.insert 3 .positive,.cycle 9,.cycle 19,.insert 2 .positive,.cycle 10,.cycle
   20,.insert 1 .positive,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle
   18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle
   14,.braid 0 0 0,.cycle 17,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.braid 0 0 0,.cycle
   13,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 15,.exposeCycle 1,.cycle 30,.cycle
   16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 11,.exposeCycle 1,.cycle 30,.cycle
   20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 30,.cycle
   22,.cycle 12,.braid 0 0 0,.cycle 19,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle
   14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   12,.braid 0 0 0,.cycle 19,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 10,.braid 0 0
   0,.cycle 21,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.exposeCycle 1,.cycle
   30,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle
   11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle
   7,.cancel 0 0,.cycle 22,.cycle 11,.insert 3 .positive,.cycle 20,.cycle 12,.insert 2
   .positive,.cycle 21,.cycle 13,.insert 1 .positive,.cycle 22,.cycle 10,.exposeCycle 1,.cycle
   34,.cycle 25,.cycle 11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle 9,.exposeCycle 1,.cycle
   34,.cycle 26,.cycle 7,.braid 0 0 0,.cycle 28,.cycle 9,.braid 0 0 0,.cycle 26,.cycle 11,.braid 0
   0 0,.cycle 24,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle 8,.exposeCycle 1,.cycle
   34,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle 4,.cancel 0 0,.cycle 29,.cycle
   3,.cancel 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle 27,.cycle 1,.cancel 0 0,.cycle 26,.cancel 0
   0,.cycle 7,.cycle 1], .trim 24 false, .fixed 4 [.cycle 24,.insert 0 .negative,.cycle 2,.cycle
   25,.insert 1 .negative,.cycle 3,.cycle 26,.insert 2 .negative,.cycle 4,.cycle 27,.insert 3
   .negative,.cycle 5,.cycle 28,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 22,.exposeCycle 1,.cycle
   31,.cycle 10,.cycle 21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 25,.exposeCycle 1,.cycle
   31,.cycle 7,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle
   26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle
   23,.braid 0 0 0,.cycle 9,.cycle 27,.cancel 0 0,.cycle 3,.cycle 26,.cancel 0 0,.cycle 2,.cycle
   25,.cancel 0 0,.cycle 1,.cycle 24,.cancel 0 0,.cycle 24,.insert 3 .negative,.cycle 2,.cycle
   20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle
   21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 22,.braid 0 0 0,.cycle 4,.cycle 20,.braid 0 0
   0,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 25,.cycle 4,.cycle 18,.exposeCycle 1,.cycle 25,.cycle
   8,.cycle 19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle 20,.braid 0 0 0,.cycle 6,.cycle 17,.braid 0
   0 0,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle 20,.exposeCycle 1,.cycle
   25,.cycle 6,.cycle 16,.exposeCycle 1,.cycle 25,.cycle 10,.cycle 17,.braid 0 0 0,.cycle 9,.cycle
   19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 11,.cycle 17,.exposeCycle
   1,.cycle 25,.cycle 9,.cycle 18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 14,.exposeCycle 1,.cycle
   25,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 16,.braid 0 0 0,.cycle
   10,.cycle 9,.braid 0 0 0,.cycle 17,.cycle 8,.exposeCycle 1,.cycle 25,.cycle 18,.cycle
   7,.exposeCycle 1,.cycle 25,.cycle 19,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle
   9,.braid 0 0 0,.cycle 17,.cycle 8,.exposeCycle 1,.cycle 25,.cycle 18,.cycle 12,.exposeCycle
   1,.cycle 25,.cycle 14,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle 9,.braid 0 0 0,.cycle
   17,.cycle 13,.cancel 0 0,.cycle 11,.cycle 12,.cancel 0 0,.cycle 10,.cycle 11,.cancel 0 0,.cycle
   9,.cycle 10,.cancel 0 0,.cycle 8,.cycle 10,.insert 3 .negative,.cycle 10,.cycle 6,.exposeCycle
   1,.cycle 19,.cycle 14,.cycle 5,.exposeCycle 1,.cycle 19,.cycle 15,.cycle 7,.exposeCycle 1,.cycle
   19,.cycle 13,.cycle 8,.braid 0 0 0,.cycle 12,.cycle 6,.braid 0 0 0,.cycle 14,.cycle
   8,.exposeCycle 1,.cycle 19,.cycle 12,.cycle 4,.exposeCycle 1,.cycle 19,.cycle 16,.cycle
   5,.exposeCycle 1,.cycle 19,.cycle 15,.cycle 6,.braid 0 0 0,.cycle 14,.cycle 3,.cancel 0 0,.cycle
   15,.cycle 2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0]]

private def path23422_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.insert 2 .positive, .cycle 10,.exposeCycle 1,.cycle 14, .cycle
   1,.exposeCycle 1,.cycle 14, .cycle 1,.cycle 2,.insert 2 .positive,.cycle 15, .cycle
   3,.exposeCycle 1,.cycle 16, .cycle 1,.cancel 0 0, .cycle 5,.cycle 2,.insert 2 .negative,.cycle
   15,.braid 0 0 0, .cycle 16,.exposeCycle 1,.cycle 16, .cycle 16,.cycle 2,.insert 2
   .negative,.cycle 17,.braid 0 0 0, .cycle 19,.insert 0 .positive,.cycle 2,.cycle 20,.insert 1
   .positive,.cycle 3,.cycle 21,.insert 2 .positive,.cycle 4,.cycle 22,.insert 3 .positive,.cycle
   5,.cycle 23,.insert 4 .positive,.cycle 6,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 28,.cycle
   6,.cycle 24,.braid 0 0 0,.cycle 5,.cycle 22,.braid 0 0 0,.cycle 7,.cycle 21,.exposeCycle
   1,.cycle 28,.cycle 8,.cycle 26,.exposeCycle 1,.cycle 28,.cycle 3,.cycle 27,.exposeCycle 1,.cycle
   28,.cycle 2,.cycle 24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle 25,.exposeCycle 1,.cycle
   28,.cycle 4,.cycle 26,.exposeCycle 1,.cycle 28,.cycle 3,.cycle 22,.braid 0 0 0,.cycle 7,.cycle
   24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle 25,.exposeCycle 1,.cycle 28,.cycle 4,.cycle
   21,.insert 1 .positive,.cycle 10,.cycle 22,.insert 2 .positive,.cycle 11,.cycle 23,.insert 3
   .positive,.cycle 12,.cycle 24,.insert 4 .positive,.cycle 13,.cycle 19,.exposeCycle 1,.cycle
   36,.cycle 18,.cycle 20,.braid 0 0 0,.cycle 17,.cycle 18,.braid 0 0 0,.cycle 19,.cycle
   17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 22,.exposeCycle 1,.cycle 36,.cycle 15,.cycle
   23,.exposeCycle 1,.cycle 36,.cycle 14,.cycle 20,.exposeCycle 1,.cycle 36,.cycle 17,.cycle
   21,.exposeCycle 1,.cycle 36,.cycle 16,.cycle 22,.exposeCycle 1,.cycle 36,.cycle 15,.cycle
   18,.braid 0 0 0,.cycle 19,.cycle 20,.exposeCycle 1,.cycle 36,.cycle 17,.cycle 21,.exposeCycle
   1,.cycle 36,.cycle 16,.cycle 17,.insert 1 .positive,.cycle 22,.cycle 18,.insert 2
   .positive,.cycle 23,.cycle 19,.insert 3 .positive,.cycle 24,.cycle 20,.insert 4 .positive,.cycle
   25,.cycle 15,.exposeCycle 1,.cycle 44,.cycle 30,.cycle 16,.exposeCycle 1,.cycle 44,.cycle
   29,.cycle 17,.exposeCycle 1,.cycle 44,.cycle 28,.cycle 18,.braid 0 0 0,.cycle 27,.cycle
   14,.exposeCycle 1,.cycle 44,.cycle 31,.cycle 15,.exposeCycle 1,.cycle 44,.cycle 30,.cycle
   16,.braid 0 0 0,.cycle 29,.cycle 18,.exposeCycle 1,.cycle 44,.cycle 27,.cycle 13,.exposeCycle
   1,.cycle 44,.cycle 32,.cycle 14,.exposeCycle 1,.cycle 44,.cycle 31,.cycle 15,.exposeCycle
   1,.cycle 44,.cycle 30,.cycle 16,.braid 0 0 0,.cycle 29,.cycle 12,.exposeCycle 1,.cycle 44,.cycle
   33,.cycle 13,.braid 0 0 0,.cycle 32,.cycle 11,.braid 0 0 0,.cycle 34,.cycle 10,.exposeCycle
   1,.cycle 44,.cycle 35,.cycle 15,.exposeCycle 1,.cycle 44,.cycle 30,.cycle 16,.exposeCycle
   1,.cycle 44,.cycle 29,.cycle 13,.exposeCycle 1,.cycle 44,.cycle 32,.cycle 14,.exposeCycle
   1,.cycle 44,.cycle 31,.cycle 15,.exposeCycle 1,.cycle 44,.cycle 30,.cycle 11,.braid 0 0 0,.cycle
   34,.cycle 13,.exposeCycle 1,.cycle 44,.cycle 32,.cycle 14,.exposeCycle 1,.cycle 44,.cycle
   31,.cycle 9,.exposeCycle 1,.cycle 44,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 44,.cycle
   35,.cycle 11,.braid 0 0 0,.cycle 34,.cycle 13,.exposeCycle 1,.cycle 44,.cycle 32,.cycle
   8,.exposeCycle 1,.cycle 44,.cycle 37,.cycle 9,.braid 0 0 0,.cycle 36,.cycle 7,.braid 0 0
   0,.cycle 38,.cycle 6,.exposeCycle 1,.cycle 44,.cycle 39,.cycle 11,.exposeCycle 1,.cycle
   44,.cycle 34,.cycle 12,.exposeCycle 1,.cycle 44,.cycle 33,.cycle 9,.exposeCycle 1,.cycle
   44,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 44,.cycle 35,.cycle 11,.exposeCycle 1,.cycle
   44,.cycle 34,.cycle 7,.braid 0 0 0,.cycle 38,.cycle 9,.exposeCycle 1,.cycle 44,.cycle 36,.cycle
   10,.exposeCycle 1,.cycle 44,.cycle 35,.cycle 5,.braid 0 0 0,.cycle 40,.cycle 7,.exposeCycle
   1,.cycle 44,.cycle 38,.cycle 8,.exposeCycle 1,.cycle 44,.cycle 37,.cycle 9,.exposeCycle 1,.cycle
   44,.cycle 36,.cycle 4,.cancel 0 0,.cycle 39,.cycle 3,.cancel 0 0,.cycle 38,.cycle 2,.cancel 0
   0,.cycle 37,.cycle 1,.cancel 0 0,.cycle 36,.cancel 0 0,.cycle 35,.insert 0 .positive,.cycle
   2,.cycle 36,.insert 1 .positive,.cycle 3,.cycle 37,.insert 2 .positive,.cycle 4,.cycle
   38,.insert 3 .positive,.cycle 5,.cycle 39,.insert 4 .positive,.cycle 6,.cycle 40,.cycle
   37,.braid 0 0 0,.cycle 8,.cycle 39,.cancel 0 0,.cycle 4,.cycle 38,.cancel 0 0,.cycle 3,.cycle
   38,.insert 1 .positive,.cycle 5,.cycle 39,.insert 2 .positive,.cycle 6,.cycle 40,.insert 3
   .positive,.cycle 7,.cycle 41,.insert 4 .positive,.cycle 8,.cycle 31,.braid 0 0 0,.cycle
   18,.cycle 30,.exposeCycle 1,.cycle 48,.cycle 19,.cycle 29,.exposeCycle 1,.cycle 48,.cycle
   20,.cycle 28,.exposeCycle 1,.cycle 48,.cycle 21,.cycle 33,.exposeCycle 1,.cycle 48,.cycle
   16,.cycle 31,.braid 0 0 0,.cycle 18,.cycle 30,.exposeCycle 1,.cycle 48,.cycle 19,.cycle
   29,.exposeCycle 1,.cycle 48,.cycle 20,.cycle 34,.exposeCycle 1,.cycle 48,.cycle 15,.cycle
   33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle 31,.braid 0 0 0,.cycle 18,.cycle 30,.exposeCycle
   1,.cycle 48,.cycle 19,.cycle 35,.exposeCycle 1,.cycle 48,.cycle 14,.cycle 34,.exposeCycle
   1,.cycle 48,.cycle 15,.cycle 33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle 31,.braid 0 0 0,.cycle
   18,.cycle 36,.cancel 0 0,.cycle 11,.cycle 35,.cancel 0 0,.cycle 10,.cycle 34,.cancel 0 0,.cycle
   9,.cycle 33,.cancel 0 0,.cycle 8,.cycle 25,.braid 0 0 0,.cycle 16,.cycle 27,.cancel 0 0,.cycle
   12,.cycle 26,.cancel 0 0,.cycle 11,.cycle 26,.insert 1 .positive,.cycle 13,.cycle 27,.insert 2
   .positive,.cycle 14,.cycle 28,.insert 3 .positive,.cycle 15,.cycle 29,.insert 4 .positive,.cycle
   16,.cycle 19,.braid 0 0 0,.cycle 26,.cycle 18,.exposeCycle 1,.cycle 44,.cycle 27,.cycle
   17,.exposeCycle 1,.cycle 44,.cycle 28,.cycle 16,.exposeCycle 1,.cycle 44,.cycle 29,.cycle
   21,.exposeCycle 1,.cycle 44,.cycle 24,.cycle 19,.braid 0 0 0,.cycle 26,.cycle 18,.exposeCycle
   1,.cycle 44,.cycle 27,.cycle 17,.exposeCycle 1,.cycle 44,.cycle 28,.cycle 22,.exposeCycle
   1,.cycle 44,.cycle 23,.cycle 21,.exposeCycle 1,.cycle 44,.cycle 24,.cycle 19,.braid 0 0 0,.cycle
   26,.cycle 18,.exposeCycle 1,.cycle 44,.cycle 27,.cycle 23,.exposeCycle 1,.cycle 44,.cycle
   22,.cycle 22,.exposeCycle 1,.cycle 44,.cycle 23,.cycle 21,.exposeCycle 1,.cycle 44,.cycle
   24,.cycle 19,.braid 0 0 0,.cycle 26,.cycle 24,.cancel 0 0,.cycle 19,.cycle 23,.cancel 0 0,.cycle
   18,.cycle 22,.cancel 0 0,.cycle 17,.cycle 21,.cancel 0 0,.cycle 16,.cycle 15,.exposeCycle
   1,.cycle 36,.cycle 22,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 17,.braid 0 0 0,.cycle
   20,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 36,.cycle
   23,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
   18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle
   14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 17,.exposeCycle
   1,.cycle 36,.cycle 20,.cycle 10,.braid 0 0 0,.cycle 27,.cycle 12,.cancel 0 0,.cycle 23,.cycle
   12,.insert 2 .positive,.cycle 25,.cycle 13,.insert 3 .positive,.cycle 26,.cycle 14,.insert 4
   .positive,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle 10,.braid 0 0 0,.cycle
   31,.cycle 12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle 13,.exposeCycle 1,.cycle 40,.cycle
   28,.cycle 6,.braid 0 0 0,.cycle 35,.cycle 8,.cancel 0 0,.cycle 31,.cycle 8,.insert 2
   .positive,.cycle 33,.cycle 9,.insert 3 .positive,.cycle 34,.cycle 10,.insert 4 .positive,.cycle
   35,.cycle 5,.cancel 0 0,.cycle 38,.cycle 5,.insert 0 .positive,.cycle 40,.cycle 6,.insert 1
   .positive,.cycle 41,.cycle 7,.insert 2 .positive,.cycle 42,.cycle 8,.insert 3 .positive,.cycle
   43,.cycle 9,.insert 4 .positive,.cycle 44,.cycle 4,.cancel 0 0,.cycle 47,.cycle 3,.cancel 0
   0,.cycle 46,.cycle 2,.cancel 0 0,.cycle 45,.cycle 1,.cancel 0 0,.cycle 44,.cancel 0 0,.cycle 5],
   .trim 42 true, .fixed 4 [.cycle 4,.cycle 37,.cancel 0 0,.cycle 3,.cycle 36,.cancel 0 0,.cycle
   2,.cycle 35,.cancel 0 0,.cycle 1,.cycle 34,.cancel 0 0,.cycle 34,.insert 3 .negative,.cycle
   2,.cycle 35,.insert 2 .negative,.cycle 3,.cycle 36,.insert 1 .negative,.cycle 4,.cycle
   37,.insert 0 .negative,.cycle 5,.cycle 38,.cycle 37,.cancel 0 0,.cycle 3,.cycle 36,.cancel 0
   0,.cycle 2,.cycle 35,.cancel 0 0,.cycle 1,.cycle 30,.cancel 0 0,.cycle 4,.cycle 33,.insert 3
   .negative,.cycle 3,.cycle 34,.insert 2 .negative,.cycle 4,.cycle 35,.insert 1 .negative,.cycle
   5,.cycle 36,.insert 0 .negative,.cycle 6,.cycle 32,.exposeCycle 1,.cycle 41,.cycle 10,.cycle
   33,.exposeCycle 1,.cycle 41,.cycle 9,.cycle 34,.braid 0 0 0,.cycle 8,.cycle 31,.exposeCycle
   1,.cycle 41,.cycle 11,.cycle 32,.braid 0 0 0,.cycle 10,.cycle 34,.exposeCycle 1,.cycle 41,.cycle
   8,.cycle 30,.braid 0 0 0,.cycle 12,.cycle 32,.exposeCycle 1,.cycle 41,.cycle 10,.cycle
   33,.exposeCycle 1,.cycle 41,.cycle 9,.cycle 29,.cancel 0 0,.cycle 11,.cycle 28,.cancel 0
   0,.cycle 10,.cycle 27,.cancel 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 12,.cycle 25,.insert 3
   .negative,.cycle 11,.cycle 26,.insert 2 .negative,.cycle 12,.cycle 27,.insert 1 .negative,.cycle
   13,.cycle 28,.insert 0 .negative,.cycle 14,.cycle 24,.exposeCycle 1,.cycle 41,.cycle 18,.cycle
   25,.exposeCycle 1,.cycle 41,.cycle 17,.cycle 26,.braid 0 0 0,.cycle 16,.cycle 23,.exposeCycle
   1,.cycle 41,.cycle 19,.cycle 24,.braid 0 0 0,.cycle 18,.cycle 26,.exposeCycle 1,.cycle 41,.cycle
   16,.cycle 22,.braid 0 0 0,.cycle 20,.cycle 24,.exposeCycle 1,.cycle 41,.cycle 18,.cycle
   25,.exposeCycle 1,.cycle 41,.cycle 17,.cycle 21,.exposeCycle 1,.cycle 41,.cycle 21,.cycle
   22,.braid 0 0 0,.cycle 20,.cycle 24,.exposeCycle 1,.cycle 41,.cycle 18,.cycle 20,.exposeCycle
   1,.cycle 41,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 41,.cycle 21,.cycle 22,.braid 0 0 0,.cycle
   20,.cycle 19,.exposeCycle 1,.cycle 41,.cycle 23,.cycle 20,.braid 0 0 0,.cycle 22,.cycle
   22,.exposeCycle 1,.cycle 41,.cycle 20,.cycle 18,.cancel 0 0,.cycle 22,.cycle 17,.cancel 0
   0,.cycle 21,.cycle 16,.cancel 0 0,.cycle 20,.cycle 15,.cancel 0 0,.cycle 19,.cycle 15,.insert 0
   .negative,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 35,.cycle 25,.cycle 12,.exposeCycle 1,.cycle
   35,.cycle 24,.cycle 13,.braid 0 0 0,.cycle 23,.cycle 10,.cancel 0 0,.cycle 24,.cycle 9,.cancel 0
   0,.cycle 23,.cycle 8,.cancel 0 0,.cycle 22,.cycle 7,.cancel 0 0,.cycle 21,.cycle 7,.insert 0
   .negative,.cycle 23,.cycle 3,.cancel 0 0,.cycle 25,.cycle 2,.cancel 0 0,.cycle 24,.cycle
   1,.cancel 0 0,.cycle 23,.cancel 0 0,.cycle 22,.insert 3 .negative,.cycle 2,.cycle 23,.insert 2
   .negative,.cycle 3,.cycle 24,.insert 1 .negative,.cycle 4,.cycle 25,.insert 0 .negative,.cycle
   5,.cycle 26,.cycle 25,.exposeCycle 1,.cycle 29,.cycle 5,.cycle 26,.exposeCycle 1,.cycle
   29,.cycle 4,.cycle 27,.braid 0 0 0,.cycle 3,.cycle 24,.cancel 0 0,.cycle 4,.cycle 23,.cancel 0
   0,.cycle 3,.cycle 22,.cancel 0 0,.cycle 2,.cycle 21,.cancel 0 0,.cycle 1,.cycle 21,.insert 0
   .negative,.cycle 3,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,.cycle 18,.exposeCycle 1,.cycle
   23,.cycle 6,.cycle 19,.braid 0 0 0,.cycle 5,.cycle 16,.cancel 0 0,.cycle 6,.cycle 15,.cancel 0
   0,.cycle 5,.cycle 14,.cancel 0 0,.cycle 4,.cycle 13,.cancel 0 0,.cycle 3,.cycle 13,.insert 0
   .negative,.cycle 5,.cycle 9,.braid 0 0 0,.cycle 9,.cycle 11,.exposeCycle 1,.cycle 17,.cycle
   7,.cycle 12,.exposeCycle 1,.cycle 17,.cycle 6,.cycle 8,.exposeCycle 1,.cycle 17,.cycle 10,.cycle
   9,.braid 0 0 0,.cycle 9,.cycle 11,.exposeCycle 1,.cycle 17,.cycle 7,.cycle 7,.braid 0 0 0,.cycle
   11,.cycle 9,.exposeCycle 1,.cycle 17,.cycle 9,.cycle 10,.exposeCycle 1,.cycle 17,.cycle 8,.cycle
   6,.exposeCycle 1,.cycle 17,.cycle 12,.cycle 7,.exposeCycle 1,.cycle 17,.cycle 11,.cycle 8,.braid
   0 0 0,.cycle 10,.cycle 5,.exposeCycle 1,.cycle 17,.cycle 13,.cycle 6,.braid 0 0 0,.cycle
   12,.cycle 8,.exposeCycle 1,.cycle 17,.cycle 10,.cycle 4,.exposeCycle 1,.cycle 17,.cycle
   14,.cycle 5,.exposeCycle 1,.cycle 17,.cycle 13,.cycle 6,.braid 0 0 0,.cycle 12,.cycle 3,.cancel
   0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]

private def path23422_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 8, .exposeCycle 5, .cycle 3, .braid 0 1 2, .cycle 2, .braid 0 1 1, .cycle 10,
   .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 9, .cancel 0 3]]

private def path23422_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 10, .braid 0
   0 1, .cycle 2, .braid 1 1 7], .trim 1 true]

private def path23422_6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .cycle 2, .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 0,
   .cycle 10, .braid 0 0 1, .cycle 2, .braid 1 1 7], .trim 1 true]

private def path23422_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 11, .exposeCycle 1, .exposeCycle 1, .braid 0 0 7],
   .trim 1 true]

private def path23422_8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 8, .cycle 7, .braid 0 0 1, .cycle 2,
   .braid 0 0 0, .exposeCycle 5, .cycle 2, .braid 2 2 2, .cycle 3, .exposeCycle 2, .exposeCycle 2,
   .exposeCycle 2, .cycle 1, .braid 0 0 2, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path23422_9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 8, .exposeCycle 5, .cycle 12, .exposeCycle 2, .braid 1 1 1, .cycle 11, .braid 0
   0 0, .cycle 2, .exposeCycle 3, .cycle 12, .exposeCycle 2, .braid 1 1 7, .cycle 1, .braid 0 0 7],
   .trim 1 false]

private def path23422_10 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 8, .cycle 6, .braid 0 1 2, .cycle 2,
   .braid 0 1 1, .exposeCycle 3, .cycle 2, .braid 2 2 2, .cycle 3, .exposeCycle 2, .exposeCycle 2,
   .exposeCycle 2, .cycle 1, .braid 0 0 2, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path23422_11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7, .exposeCycle 6, .cycle 12, .exposeCycle 2, .braid 1 1 1, .cycle 11,
   .exposeCycle 5, .braid 0 0 0, .cycle 7, .exposeCycle 6, .cycle 4, .exposeCycle 2, .cycle 1,
   .exposeCycle 2, .braid 1 1 2, .cycle 1, .braid 0 0 2], .trim 1 false]

private def shortenings23422 : ShorteningTable 5 :=
  [([p 0,m 1,p 0,m 1,p 2,p 2,p 4,m 3,m 2,p 1,p 4,m 3,m 2], path23422_0),
   ([p 0,m 1,p 0,m 1,p 2,p 2,p 4,m 3,p 2,m 1,p 4,m 3,m 2], path23422_1),
   ([p 0,m 1,p 0,m 1,p 2,p 2,m 3,m 2,p 1,p 4,m 3,m 2,p 4], path23422_2),
   ([p 0,m 1,p 0,m 1,p 2,p 2,m 3,p 2,m 1,p 4,m 3,m 2,p 4], path23422_3),
   ([p 0,m 1,p 0,m 2,m 1,m 3,p 2,p 1,p 4,m 3,p 2,p 2,p 4], path23422_4),
   ([p 0,m 1,p 0,p 2,p 1,m 3,p 2,m 1,p 4,m 3,m 2,m 2,p 4], path23422_5),
   ([p 0,m 1,p 0,p 2,p 1,p 4,m 3,p 2,m 1,p 2,p 4,m 3,m 2], path23422_6),
   ([p 0,m 1,p 0,p 2,p 1,m 3,p 2,m 1,p 2,p 4,m 3,m 2,p 4], path23422_5),
   ([p 0,m 1,p 0,p 2,m 1,p 2,p 1,m 4,p 3,p 2,m 4,p 3,m 2], path23422_7),
   ([p 0,m 1,p 0,p 2,m 1,p 2,p 1,p 3,p 2,m 4,p 3,m 2,m 4], path23422_7),
   ([p 0,m 1,p 0,m 1,m 2,m 1,p 4,m 3,p 2,p 4,m 3,p 2,p 2], path23422_8),
   ([p 0,m 1,p 0,m 1,m 2,p 1,p 4,m 3,m 2,p 4,m 3,p 2,p 2], path23422_9),
   ([p 0,m 1,p 0,m 1,m 2,m 1,m 3,p 2,p 4,m 3,p 2,p 2,p 4], path23422_10),
   ([p 0,m 1,p 0,m 1,m 2,p 1,m 3,m 2,p 4,m 3,p 2,p 2,p 4], path23422_11)]

private theorem shortenings23422_checked : checkShorteningTable shortenings23422 = true := by
  decide +kernel

def finish23422 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings23422 w

theorem finish23422_sound (w : BraidWord 5) (accepted : finish23422 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings23422 shortenings23422_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
