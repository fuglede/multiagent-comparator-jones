import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def replay0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 8, .exposeCycle 3, .cycle 2, .braid 0 0 2, .cycle 1, .braid 0 0 2, .cycle 4,
   .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]

private def replay1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6], .flype 0 2 5 true, .fixed 5 [.cycle 3, .exposeCycle 3, .cycle 1,
   .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7, .exposeCycle 3, .cycle 2, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 5,
   .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]

private def replay3 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 5 true, .fixed 5 [.cycle 3, .exposeCycle 3, .cycle 1, .exposeCycle 2, .cycle 1,
   .braid 0 0 4, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0],
   .trim 1 true]

private def replay5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]

private def replay7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.cycle
   2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 4,
   .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
   2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 12, .braid 0 0
   0], .trim 1 true]

private def replay9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .positive,.cycle
   13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 1,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle
   1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 3,.exposeCycle 1,.cycle 14,
   .cycle 1,.cancel 0 0, .cycle 3,.cycle 2,.exposeCycle 1,.cycle 12,.cycle 11,.cycle 3,.insert 2
   .negative,.cycle 12,.cycle 4,.insert 3 .negative,.cycle 13, .cycle 17,.insert 0 .negative,.cycle
   2,.cycle 18,.insert 1 .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle
   20,.insert 3 .negative,.cycle 5,.cycle 21,.insert 4 .negative,.cycle 6,.cycle 22,.cycle
   21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle
   23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0 0,.cycle 3,.cycle 20,.exposeCycle
   1,.cycle 26,.cycle 7,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle
   5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
   20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle
   22,.braid 0 0 0,.cycle 5,.cycle 18,.cancel 0 0,.cycle 7,.cycle 18,.insert 0 .negative,.cycle
   9,.cycle 19,.insert 1 .negative,.cycle 10,.cycle 20,.insert 2 .negative,.cycle 11,.cycle
   21,.insert 3 .negative,.cycle 12,.cycle 22,.insert 4 .negative,.cycle 13,.cycle 17,.exposeCycle
   1,.cycle 34,.cycle 18,.cycle 18,.braid 0 0 0,.cycle 17,.cycle 16,.braid 0 0 0,.cycle 19,.cycle
   15,.exposeCycle 1,.cycle 34,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle
   21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle 18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle
   19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle
   16,.braid 0 0 0,.cycle 19,.cycle 18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle 19,.exposeCycle
   1,.cycle 34,.cycle 16,.cycle 14,.cancel 0 0,.cycle 19,.cycle 14,.insert 0 .negative,.cycle
   21,.cycle 15,.insert 1 .negative,.cycle 22,.cycle 16,.insert 2 .negative,.cycle 23,.cycle
   17,.insert 3 .negative,.cycle 24,.cycle 18,.insert 4 .negative,.cycle 25,.cycle 13,.cancel 0
   0,.cycle 28,.cycle 13,.insert 0 .negative,.cycle 30,.cycle 14,.insert 1 .negative,.cycle
   31,.cycle 15,.insert 2 .negative,.cycle 32,.cycle 16,.insert 3 .negative,.cycle 33,.cycle
   17,.insert 4 .negative,.cycle 34,.cycle 12,.exposeCycle 1,.cycle 50,.cycle 39,.cycle
   11,.exposeCycle 1,.cycle 50,.cycle 40,.cycle 10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle
   13,.exposeCycle 1,.cycle 50,.cycle 38,.cycle 14,.braid 0 0 0,.cycle 37,.cycle 12,.braid 0 0
   0,.cycle 39,.cycle 16,.exposeCycle 1,.cycle 50,.cycle 35,.cycle 14,.exposeCycle 1,.cycle
   50,.cycle 37,.cycle 15,.exposeCycle 1,.cycle 50,.cycle 36,.cycle 11,.exposeCycle 1,.cycle
   50,.cycle 40,.cycle 12,.braid 0 0 0,.cycle 39,.cycle 14,.exposeCycle 1,.cycle 50,.cycle
   37,.cycle 9,.exposeCycle 1,.cycle 50,.cycle 42,.cycle 8,.exposeCycle 1,.cycle 50,.cycle
   43,.cycle 10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 11,.braid 0 0 0,.cycle 40,.cycle 9,.braid
   0 0 0,.cycle 42,.cycle 7,.braid 0 0 0,.cycle 44,.cycle 9,.exposeCycle 1,.cycle 50,.cycle
   42,.cycle 11,.exposeCycle 1,.cycle 50,.cycle 40,.cycle 13,.exposeCycle 1,.cycle 50,.cycle
   38,.cycle 12,.exposeCycle 1,.cycle 50,.cycle 39,.cycle 10,.exposeCycle 1,.cycle 50,.cycle
   41,.cycle 11,.exposeCycle 1,.cycle 50,.cycle 40,.cycle 6,.exposeCycle 1,.cycle 50,.cycle
   45,.cycle 7,.braid 0 0 0,.cycle 44,.cycle 9,.exposeCycle 1,.cycle 50,.cycle 42,.cycle
   10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 5,.exposeCycle 1,.cycle 50,.cycle 46,.cycle
   6,.exposeCycle 1,.cycle 50,.cycle 45,.cycle 7,.braid 0 0 0,.cycle 44,.cycle 9,.exposeCycle
   1,.cycle 50,.cycle 42,.cycle 4,.cancel 0 0,.cycle 45,.cycle 3,.cancel 0 0,.cycle 44,.cycle
   2,.cancel 0 0,.cycle 43,.cycle 1,.cancel 0 0,.cycle 42,.cancel 0 0,.cycle 41,.insert 0
   .negative,.cycle 2,.cycle 42,.insert 1 .negative,.cycle 3,.cycle 43,.insert 2 .negative,.cycle
   4,.cycle 44,.insert 3 .negative,.cycle 5,.cycle 45,.insert 4 .negative,.cycle 6,.cycle 46,.cycle
   45,.exposeCycle 1,.cycle 50,.cycle 6,.cycle 46,.exposeCycle 1,.cycle 50,.cycle 5,.cycle
   47,.braid 0 0 0,.cycle 4,.cycle 49,.exposeCycle 1,.cycle 50,.cycle 2,.cycle 44,.exposeCycle
   1,.cycle 50,.cycle 7,.cycle 45,.braid 0 0 0,.cycle 6,.cycle 47,.exposeCycle 1,.cycle 50,.cycle
   4,.cycle 48,.exposeCycle 1,.cycle 50,.cycle 3,.cycle 43,.exposeCycle 1,.cycle 50,.cycle 8,.cycle
   44,.exposeCycle 1,.cycle 50,.cycle 7,.cycle 45,.braid 0 0 0,.cycle 6,.cycle 47,.exposeCycle
   1,.cycle 50,.cycle 4,.cycle 37,.braid 0 0 0,.cycle 14,.cycle 36,.exposeCycle 1,.cycle 50,.cycle
   15,.cycle 35,.exposeCycle 1,.cycle 50,.cycle 16,.cycle 34,.exposeCycle 1,.cycle 50,.cycle
   17,.cycle 39,.exposeCycle 1,.cycle 50,.cycle 12,.cycle 37,.braid 0 0 0,.cycle 14,.cycle
   36,.exposeCycle 1,.cycle 50,.cycle 15,.cycle 35,.exposeCycle 1,.cycle 50,.cycle 16,.cycle
   40,.exposeCycle 1,.cycle 50,.cycle 11,.cycle 39,.exposeCycle 1,.cycle 50,.cycle 12,.cycle
   37,.braid 0 0 0,.cycle 14,.cycle 36,.exposeCycle 1,.cycle 50,.cycle 15,.cycle 41,.exposeCycle
   1,.cycle 50,.cycle 10,.cycle 40,.exposeCycle 1,.cycle 50,.cycle 11,.cycle 39,.exposeCycle
   1,.cycle 50,.cycle 12,.cycle 37,.braid 0 0 0,.cycle 14,.cycle 42,.cancel 0 0,.cycle 7,.cycle
   41,.cancel 0 0,.cycle 6,.cycle 40,.cancel 0 0,.cycle 5,.cycle 39,.cancel 0 0,.cycle 4,.cycle
   38,.cancel 0 0,.cycle 3,.cycle 38,.insert 4 .negative,.cycle 5,.cycle 31,.braid 0 0 0,.cycle
   12,.cycle 33,.cancel 0 0,.cycle 8,.cycle 33,.insert 2 .negative,.cycle 10,.cycle 34,.insert 3
   .negative,.cycle 11,.cycle 35,.insert 4 .negative,.cycle 12,.cycle 25,.braid 0 0 0,.cycle
   22,.cycle 24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle 23,.exposeCycle 1,.cycle 46,.cycle
   24,.cycle 22,.exposeCycle 1,.cycle 46,.cycle 25,.cycle 27,.exposeCycle 1,.cycle 46,.cycle
   20,.cycle 25,.braid 0 0 0,.cycle 22,.cycle 24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle
   23,.exposeCycle 1,.cycle 46,.cycle 24,.cycle 28,.exposeCycle 1,.cycle 46,.cycle 19,.cycle
   27,.exposeCycle 1,.cycle 46,.cycle 20,.cycle 25,.braid 0 0 0,.cycle 22,.cycle 24,.exposeCycle
   1,.cycle 46,.cycle 23,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle 28,.exposeCycle
   1,.cycle 46,.cycle 19,.cycle 27,.exposeCycle 1,.cycle 46,.cycle 20,.cycle 25,.braid 0 0 0,.cycle
   22,.cycle 30,.cancel 0 0,.cycle 15,.cycle 29,.cancel 0 0,.cycle 14,.cycle 28,.cancel 0 0,.cycle
   13,.cycle 27,.cancel 0 0,.cycle 12,.cycle 26,.cancel 0 0,.cycle 11,.cycle 26,.insert 4
   .negative,.cycle 13,.cycle 16,.braid 0 0 0,.cycle 23,.cycle 15,.exposeCycle 1,.cycle 38,.cycle
   24,.cycle 14,.exposeCycle 1,.cycle 38,.cycle 25,.cycle 13,.exposeCycle 1,.cycle 38,.cycle
   26,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 16,.braid 0 0 0,.cycle 23,.cycle
   15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 38,.cycle 25,.cycle
   19,.exposeCycle 1,.cycle 38,.cycle 20,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle
   16,.braid 0 0 0,.cycle 23,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 20,.exposeCycle
   1,.cycle 38,.cycle 19,.cycle 19,.exposeCycle 1,.cycle 38,.cycle 20,.cycle 18,.exposeCycle
   1,.cycle 38,.cycle 21,.cycle 16,.braid 0 0 0,.cycle 23,.cycle 21,.cancel 0 0,.cycle 16,.cycle
   20,.cancel 0 0,.cycle 15,.cycle 19,.cancel 0 0,.cycle 14,.cycle 18,.cancel 0 0,.cycle 13,.cycle
   17,.cancel 0 0,.cycle 12,.cycle 17,.insert 4 .negative,.cycle 14,.cycle 12,.exposeCycle 1,.cycle
   30,.cycle 19,.cycle 13,.braid 0 0 0,.cycle 18,.cycle 11,.braid 0 0 0,.cycle 20,.cycle
   10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle
   14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   11,.braid 0 0 0,.cycle 20,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle
   1,.cycle 30,.cycle 17,.cycle 6,.braid 0 0 0,.cycle 25,.cycle 5,.exposeCycle 1,.cycle 30,.cycle
   26,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle 6,.braid 0 0 0,.cycle 25,.cycle 9,.cancel
   0 0,.cycle 20,.cycle 8,.cancel 0 0,.cycle 19,.cycle 8,.insert 3 .negative,.cycle 21,.cycle
   9,.insert 4 .negative,.cycle 22,.cycle 4,.cancel 0 0,.cycle 25,.cycle 3,.cancel 0 0,.cycle
   24,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle 5,.cycle 2],
   .trim 20 true, .fixed 4 [.cycle 1,.cycle 18,.cancel 0 0,.cycle 18,.insert 3 .positive,.cycle
   2,.cycle 19,.insert 2 .positive,.cycle 3,.cycle 20,.insert 1 .positive,.cycle 4,.cycle
   21,.insert 0 .positive,.cycle 5,.cycle 22,.cycle 21,.cancel 0 0,.cycle 3,.cycle 20,.cancel 0
   0,.cycle 2,.cycle 19,.cancel 0 0,.cycle 1,.cycle 20,.insert 1 .positive,.cycle 2,.cycle
   21,.insert 0 .positive,.cycle 3,.cycle 19,.braid 0 0 0,.cycle 5,.cycle 16,.exposeCycle 1,.cycle
   23,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 7,.cycle 19,.exposeCycle 1,.cycle 23,.cycle 5,.cycle
   15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle 16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle
   17,.braid 0 0 0,.cycle 7,.cycle 14,.exposeCycle 1,.cycle 23,.cycle 10,.cycle 15,.braid 0 0
   0,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 23,.cycle 7,.cycle 18,.insert 3 .positive,.cycle
   8,.cycle 19,.insert 2 .positive,.cycle 9,.cycle 20,.insert 1 .positive,.cycle 10,.cycle
   17,.exposeCycle 1,.cycle 29,.cycle 13,.cycle 18,.exposeCycle 1,.cycle 29,.cycle 12,.cycle
   16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle 14,.braid 0 0 0,.cycle 16,.cycle 16,.braid 0 0
   0,.cycle 14,.cycle 18,.braid 0 0 0,.cycle 12,.cycle 17,.exposeCycle 1,.cycle 29,.cycle 13,.cycle
   15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle 16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle
   12,.cancel 0 0,.cycle 16,.cycle 11,.cancel 0 0,.cycle 15,.cycle 10,.cancel 0 0,.cycle 14,.cycle
   9,.cancel 0 0,.cycle 13,.cycle 9,.insert 0 .positive,.cycle 15,.cycle 10,.insert 3
   .positive,.cycle 16,.cycle 11,.insert 2 .positive,.cycle 17,.cycle 12,.insert 1 .positive,.cycle
   18,.cycle 9,.exposeCycle 1,.cycle 29,.cycle 21,.cycle 10,.exposeCycle 1,.cycle 29,.cycle
   20,.cycle 8,.exposeCycle 1,.cycle 29,.cycle 22,.cycle 6,.braid 0 0 0,.cycle 24,.cycle 8,.braid 0
   0 0,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 20,.cycle 9,.exposeCycle 1,.cycle 29,.cycle
   21,.cycle 7,.exposeCycle 1,.cycle 29,.cycle 23,.cycle 8,.exposeCycle 1,.cycle 29,.cycle
   22,.cycle 9,.insert 3 .positive,.cycle 23,.cycle 10,.insert 2 .positive,.cycle 24,.cycle
   11,.insert 1 .positive,.cycle 25,.cycle 8,.exposeCycle 1,.cycle 35,.cycle 28,.cycle
   9,.exposeCycle 1,.cycle 35,.cycle 27,.cycle 7,.exposeCycle 1,.cycle 35,.cycle 29,.cycle 5,.braid
   0 0 0,.cycle 31,.cycle 7,.braid 0 0 0,.cycle 29,.cycle 9,.braid 0 0 0,.cycle 27,.cycle
   8,.exposeCycle 1,.cycle 35,.cycle 28,.cycle 6,.exposeCycle 1,.cycle 35,.cycle 30,.cycle
   7,.exposeCycle 1,.cycle 35,.cycle 29,.cycle 3,.cancel 0 0,.cycle 31,.cycle 2,.cancel 0 0,.cycle
   30,.cycle 1,.cancel 0 0,.cycle 29,.cancel 0 0,.cycle 28,.insert 3 .positive,.cycle 2,.cycle
   29,.insert 2 .positive,.cycle 3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 31,.insert 0
   .positive,.cycle 5,.cycle 32,.cycle 31,.exposeCycle 1,.cycle 35,.cycle 5,.cycle 30,.exposeCycle
   1,.cycle 35,.cycle 6,.cycle 32,.braid 0 0 0,.cycle 4,.cycle 34,.exposeCycle 1,.cycle 35,.cycle
   2,.cycle 31,.exposeCycle 1,.cycle 35,.cycle 5,.cycle 32,.braid 0 0 0,.cycle 4,.cycle
   29,.exposeCycle 1,.cycle 35,.cycle 7,.cycle 30,.braid 0 0 0,.cycle 6,.cycle 32,.exposeCycle
   1,.cycle 35,.cycle 4,.cycle 28,.braid 0 0 0,.cycle 8,.cycle 30,.exposeCycle 1,.cycle 35,.cycle
   6,.cycle 31,.exposeCycle 1,.cycle 35,.cycle 5,.cycle 27,.exposeCycle 1,.cycle 35,.cycle 9,.cycle
   28,.braid 0 0 0,.cycle 8,.cycle 30,.exposeCycle 1,.cycle 35,.cycle 6,.cycle 26,.braid 0 0
   0,.cycle 10,.cycle 28,.exposeCycle 1,.cycle 35,.cycle 8,.cycle 29,.exposeCycle 1,.cycle
   35,.cycle 7,.cycle 25,.cancel 0 0,.cycle 9,.cycle 24,.cancel 0 0,.cycle 8,.cycle 23,.cancel 0
   0,.cycle 7,.cycle 18,.exposeCycle 1,.cycle 29,.cycle 12,.cycle 19,.exposeCycle 1,.cycle
   29,.cycle 11,.cycle 20,.braid 0 0 0,.cycle 10,.cycle 17,.cancel 0 0,.cycle 11,.cycle 16,.cancel
   0 0,.cycle 10,.cycle 15,.cancel 0 0,.cycle 9,.cycle 10,.cancel 0 0,.cycle 12,.cycle 9,.cancel 0
   0,.cycle 11,.cycle 8,.cancel 0 0,.cycle 10,.cycle 3,.cancel 0 0,.cycle 13,.cycle 2,.cancel 0
   0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]

private def replay10 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1], .flype 10 2 6 true, .fixed 5 [.cycle 2,
   .braid 0 0 0, .cycle 2, .exposeCycle 3, .braid 0 2 2, .cycle 4, .braid 0 0 2, .cycle 2, .braid 0
   0 1, .cycle 2, .cancel 0 1]]

private def replay11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 2, .braid 0 1 1, .cycle 7, .braid 0 3
   4], .exchange 1 8 false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]

private def replay12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 1 1 1], .flype 10 2 6 true, .fixed 5 [.cycle 2, .braid 0 0 0, .cycle
   2, .exposeCycle 3, .braid 0 2 2, .cycle 4, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2,
   .cancel 0 1]]

private def replay13 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 0 1 1, .cycle 7, .braid 0 3 4], .exchange 1 8
   false, .fixed 5 [.braid 0 0 0, .cycle 8, .cancel 0 4]]

private def replay14 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .positive,.cycle
   13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0,
   .cycle 9,.cycle 2,.insert 2 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 16,
   .cycle 1,.braid 0 0 0, .cycle 3,.cycle 1,.braid 0 0 0,.cycle 16,.exposeCycle 1,.cycle 16,.cycle
   4,.insert 3 .positive,.cycle 15,.cycle 5,.insert 2 .positive,.cycle 16,.cycle 3,.exposeCycle
   1,.cycle 20,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.braid 0 0 0,.cycle 18,.cycle
   2,.exposeCycle 1,.cycle 20,.cycle 19,.braid 0 0 0, .cycle 21,.insert 4 .positive,.cycle 2,.cycle
   22,.insert 3 .positive,.cycle 3,.cycle 23,.insert 2 .positive,.cycle 4,.cycle 24,.insert 1
   .positive,.cycle 5,.cycle 25,.insert 0 .positive,.cycle 6,.cycle 26,.cycle 25,.braid 0 0
   0,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 27,.exposeCycle 1,.cycle 30,.cycle
   4,.cycle 25,.braid 0 0 0,.cycle 6,.cycle 28,.exposeCycle 1,.cycle 30,.cycle 3,.cycle
   27,.exposeCycle 1,.cycle 30,.cycle 4,.cycle 29,.exposeCycle 1,.cycle 30,.cycle 2,.cycle
   28,.exposeCycle 1,.cycle 30,.cycle 3,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 25,.exposeCycle
   1,.cycle 30,.cycle 6,.cycle 26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle 27,.exposeCycle 1,.cycle
   30,.cycle 4,.cycle 22,.cancel 0 0,.cycle 7,.cycle 26,.insert 4 .positive,.cycle 5,.cycle
   27,.insert 3 .positive,.cycle 6,.cycle 28,.insert 2 .positive,.cycle 7,.cycle 29,.insert 1
   .positive,.cycle 8,.cycle 30,.insert 0 .positive,.cycle 9,.cycle 25,.exposeCycle 1,.cycle
   38,.cycle 14,.cycle 26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle 27,.exposeCycle 1,.cycle
   38,.cycle 12,.cycle 28,.braid 0 0 0,.cycle 11,.cycle 24,.exposeCycle 1,.cycle 38,.cycle
   15,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle 26,.braid 0 0 0,.cycle 13,.cycle
   28,.exposeCycle 1,.cycle 38,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle
   24,.braid 0 0 0,.cycle 15,.cycle 26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle 27,.exposeCycle
   1,.cycle 38,.cycle 12,.cycle 22,.braid 0 0 0,.cycle 17,.cycle 24,.exposeCycle 1,.cycle 38,.cycle
   15,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle 26,.exposeCycle 1,.cycle 38,.cycle
   13,.cycle 21,.braid 0 0 0,.cycle 18,.cycle 20,.exposeCycle 1,.cycle 38,.cycle 19,.cycle
   23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 21,.braid 0 0 0,.cycle 18,.cycle 24,.exposeCycle
   1,.cycle 38,.cycle 15,.cycle 23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 25,.exposeCycle
   1,.cycle 38,.cycle 14,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 19,.braid 0 0 0,.cycle
   20,.cycle 21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 22,.exposeCycle 1,.cycle 38,.cycle
   17,.cycle 23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 18,.exposeCycle 1,.cycle 38,.cycle
   21,.cycle 19,.exposeCycle 1,.cycle 38,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 38,.cycle
   19,.cycle 21,.braid 0 0 0,.cycle 18,.cycle 17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle
   18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 19,.braid 0 0 0,.cycle 20,.cycle 21,.exposeCycle
   1,.cycle 38,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 38,.cycle 23,.cycle 17,.exposeCycle
   1,.cycle 38,.cycle 22,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 19,.braid 0 0 0,.cycle
   20,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 16,.exposeCycle 1,.cycle 38,.cycle
   23,.cycle 17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle 18,.braid 0 0 0,.cycle 21,.cycle
   14,.cancel 0 0,.cycle 23,.cycle 18,.insert 4 .positive,.cycle 21,.cycle 19,.insert 3
   .positive,.cycle 22,.cycle 20,.insert 2 .positive,.cycle 23,.cycle 21,.insert 1 .positive,.cycle
   24,.cycle 22,.insert 0 .positive,.cycle 25,.cycle 17,.exposeCycle 1,.cycle 46,.cycle 30,.cycle
   18,.exposeCycle 1,.cycle 46,.cycle 29,.cycle 19,.exposeCycle 1,.cycle 46,.cycle 28,.cycle
   20,.braid 0 0 0,.cycle 27,.cycle 16,.exposeCycle 1,.cycle 46,.cycle 31,.cycle 17,.exposeCycle
   1,.cycle 46,.cycle 30,.cycle 18,.braid 0 0 0,.cycle 29,.cycle 20,.exposeCycle 1,.cycle 46,.cycle
   27,.cycle 15,.exposeCycle 1,.cycle 46,.cycle 32,.cycle 16,.braid 0 0 0,.cycle 31,.cycle
   18,.exposeCycle 1,.cycle 46,.cycle 29,.cycle 19,.exposeCycle 1,.cycle 46,.cycle 28,.cycle
   14,.braid 0 0 0,.cycle 33,.cycle 16,.exposeCycle 1,.cycle 46,.cycle 31,.cycle 17,.exposeCycle
   1,.cycle 46,.cycle 30,.cycle 18,.exposeCycle 1,.cycle 46,.cycle 29,.cycle 13,.exposeCycle
   1,.cycle 46,.cycle 34,.cycle 14,.exposeCycle 1,.cycle 46,.cycle 33,.cycle 15,.braid 0 0 0,.cycle
   32,.cycle 17,.exposeCycle 1,.cycle 46,.cycle 30,.cycle 12,.braid 0 0 0,.cycle 35,.cycle
   11,.exposeCycle 1,.cycle 46,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 46,.cycle 37,.cycle
   9,.exposeCycle 1,.cycle 46,.cycle 38,.cycle 14,.exposeCycle 1,.cycle 46,.cycle 33,.cycle
   12,.braid 0 0 0,.cycle 35,.cycle 11,.exposeCycle 1,.cycle 46,.cycle 36,.cycle 15,.exposeCycle
   1,.cycle 46,.cycle 32,.cycle 14,.exposeCycle 1,.cycle 46,.cycle 33,.cycle 12,.braid 0 0 0,.cycle
   35,.cycle 16,.exposeCycle 1,.cycle 46,.cycle 31,.cycle 15,.exposeCycle 1,.cycle 46,.cycle
   32,.cycle 14,.exposeCycle 1,.cycle 46,.cycle 33,.cycle 10,.braid 0 0 0,.cycle 37,.cycle
   12,.exposeCycle 1,.cycle 46,.cycle 35,.cycle 13,.exposeCycle 1,.cycle 46,.cycle 34,.cycle
   8,.braid 0 0 0,.cycle 39,.cycle 10,.exposeCycle 1,.cycle 46,.cycle 37,.cycle 11,.exposeCycle
   1,.cycle 46,.cycle 36,.cycle 12,.exposeCycle 1,.cycle 46,.cycle 35,.cycle 7,.exposeCycle
   1,.cycle 46,.cycle 40,.cycle 6,.exposeCycle 1,.cycle 46,.cycle 41,.cycle 5,.exposeCycle 1,.cycle
   46,.cycle 42,.cycle 8,.braid 0 0 0,.cycle 39,.cycle 7,.exposeCycle 1,.cycle 46,.cycle 40,.cycle
   10,.exposeCycle 1,.cycle 46,.cycle 37,.cycle 11,.exposeCycle 1,.cycle 46,.cycle 36,.cycle
   8,.braid 0 0 0,.cycle 39,.cycle 10,.exposeCycle 1,.cycle 46,.cycle 37,.cycle 6,.braid 0 0
   0,.cycle 41,.cycle 8,.exposeCycle 1,.cycle 46,.cycle 39,.cycle 9,.exposeCycle 1,.cycle 46,.cycle
   38,.cycle 4,.cancel 0 0,.cycle 41,.cycle 3,.cancel 0 0,.cycle 40,.cycle 2,.cancel 0 0,.cycle
   39,.cycle 1,.cancel 0 0,.cycle 38,.cancel 0 0,.cycle 37,.insert 4 .positive,.cycle 2,.cycle
   38,.insert 3 .positive,.cycle 3,.cycle 39,.insert 2 .positive,.cycle 4,.cycle 40,.insert 1
   .positive,.cycle 5,.cycle 41,.insert 0 .positive,.cycle 6,.cycle 42,.cycle 41,.cancel 0 0,.cycle
   4,.cycle 45,.insert 3 .positive,.cycle 2,.cycle 46,.insert 2 .positive,.cycle 3,.cycle
   47,.insert 1 .positive,.cycle 4,.cycle 44,.exposeCycle 1,.cycle 50,.cycle 7,.cycle
   45,.exposeCycle 1,.cycle 50,.cycle 6,.cycle 43,.exposeCycle 1,.cycle 50,.cycle 8,.cycle
   41,.braid 0 0 0,.cycle 10,.cycle 43,.braid 0 0 0,.cycle 8,.cycle 45,.braid 0 0 0,.cycle 6,.cycle
   44,.exposeCycle 1,.cycle 50,.cycle 7,.cycle 42,.exposeCycle 1,.cycle 50,.cycle 9,.cycle
   43,.exposeCycle 1,.cycle 50,.cycle 8,.cycle 38,.cancel 0 0,.cycle 11,.cycle 37,.cancel 0
   0,.cycle 10,.cycle 36,.cancel 0 0,.cycle 9,.cycle 35,.cancel 0 0,.cycle 8,.cycle 34,.cancel 0
   0,.cycle 7,.cycle 34,.insert 0 .positive,.cycle 9,.cycle 29,.cancel 0 0,.cycle 12,.cycle
   33,.insert 3 .positive,.cycle 10,.cycle 34,.insert 2 .positive,.cycle 11,.cycle 35,.insert 1
   .positive,.cycle 12,.cycle 32,.exposeCycle 1,.cycle 46,.cycle 15,.cycle 33,.exposeCycle 1,.cycle
   46,.cycle 14,.cycle 31,.exposeCycle 1,.cycle 46,.cycle 16,.cycle 29,.braid 0 0 0,.cycle
   18,.cycle 31,.braid 0 0 0,.cycle 16,.cycle 33,.braid 0 0 0,.cycle 14,.cycle 32,.exposeCycle
   1,.cycle 46,.cycle 15,.cycle 30,.exposeCycle 1,.cycle 46,.cycle 17,.cycle 31,.exposeCycle
   1,.cycle 46,.cycle 16,.cycle 26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 27,.exposeCycle
   1,.cycle 46,.cycle 20,.cycle 28,.braid 0 0 0,.cycle 19,.cycle 30,.exposeCycle 1,.cycle 46,.cycle
   17,.cycle 25,.exposeCycle 1,.cycle 46,.cycle 22,.cycle 26,.braid 0 0 0,.cycle 21,.cycle
   28,.exposeCycle 1,.cycle 46,.cycle 19,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle
   24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle 25,.exposeCycle 1,.cycle 46,.cycle 22,.cycle
   26,.braid 0 0 0,.cycle 21,.cycle 28,.exposeCycle 1,.cycle 46,.cycle 19,.cycle 23,.exposeCycle
   1,.cycle 46,.cycle 24,.cycle 24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle 25,.braid 0 0 0,.cycle
   22,.cycle 27,.exposeCycle 1,.cycle 46,.cycle 20,.cycle 22,.cancel 0 0,.cycle 23,.cycle
   21,.cancel 0 0,.cycle 22,.cycle 20,.cancel 0 0,.cycle 21,.cycle 19,.cancel 0 0,.cycle 20,.cycle
   18,.cancel 0 0,.cycle 19,.cycle 18,.insert 0 .positive,.cycle 21,.cycle 13,.exposeCycle 1,.cycle
   38,.cycle 26,.cycle 14,.braid 0 0 0,.cycle 25,.cycle 16,.exposeCycle 1,.cycle 38,.cycle
   23,.cycle 17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle 12,.cancel 0 0,.cycle 25,.cycle
   11,.cancel 0 0,.cycle 24,.cycle 10,.cancel 0 0,.cycle 23,.cycle 12,.insert 2 .positive,.cycle
   23,.cycle 13,.insert 1 .positive,.cycle 24,.cycle 14,.insert 0 .positive,.cycle 25,.cycle
   11,.exposeCycle 1,.cycle 38,.cycle 28,.cycle 12,.braid 0 0 0,.cycle 27,.cycle 10,.braid 0 0
   0,.cycle 29,.cycle 12,.exposeCycle 1,.cycle 38,.cycle 27,.cycle 7,.braid 0 0 0,.cycle 32,.cycle
   6,.exposeCycle 1,.cycle 38,.cycle 33,.cycle 9,.exposeCycle 1,.cycle 38,.cycle 30,.cycle 7,.braid
   0 0 0,.cycle 32,.cycle 10,.exposeCycle 1,.cycle 38,.cycle 29,.cycle 9,.exposeCycle 1,.cycle
   38,.cycle 30,.cycle 11,.exposeCycle 1,.cycle 38,.cycle 28,.cycle 10,.exposeCycle 1,.cycle
   38,.cycle 29,.cycle 5,.braid 0 0 0,.cycle 34,.cycle 7,.exposeCycle 1,.cycle 38,.cycle 32,.cycle
   8,.exposeCycle 1,.cycle 38,.cycle 31,.cycle 9,.exposeCycle 1,.cycle 38,.cycle 30,.cycle
   4,.cancel 0 0,.cycle 33,.cycle 3,.cancel 0 0,.cycle 32,.cycle 2,.cancel 0 0,.cycle 31,.cycle
   1,.cancel 0 0,.cycle 30,.cancel 0 0,.braid 0 0 0,.cycle 2], .trim 28 false, .fixed 4 [.cycle
   1,.cycle 26,.cancel 0 0,.cycle 26,.insert 0 .negative,.cycle 2,.cycle 27,.insert 1
   .negative,.cycle 3,.cycle 28,.insert 2 .negative,.cycle 4,.cycle 29,.insert 3 .negative,.cycle
   5,.cycle 30,.cycle 25,.braid 0 0 0,.cycle 9,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle
   25,.braid 0 0 0,.cycle 9,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle 28,.exposeCycle
   1,.cycle 33,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle 25,.braid 0 0 0,.cycle
   9,.cycle 29,.cancel 0 0,.cycle 3,.cycle 28,.cancel 0 0,.cycle 2,.cycle 27,.cancel 0 0,.cycle
   1,.cycle 26,.cancel 0 0,.cycle 26,.insert 3 .negative,.cycle 2,.cycle 23,.insert 1
   .negative,.cycle 7,.cycle 24,.insert 2 .negative,.cycle 8,.cycle 25,.insert 3 .negative,.cycle
   9,.cycle 17,.braid 0 0 0,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 33,.cycle 18,.cycle
   15,.exposeCycle 1,.cycle 33,.cycle 19,.cycle 19,.exposeCycle 1,.cycle 33,.cycle 15,.cycle
   17,.braid 0 0 0,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 33,.cycle 18,.cycle 20,.exposeCycle
   1,.cycle 33,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 33,.cycle 15,.cycle 17,.braid 0 0 0,.cycle
   17,.cycle 21,.cancel 0 0,.cycle 11,.cycle 20,.cancel 0 0,.cycle 10,.cycle 19,.cancel 0 0,.cycle
   9,.cycle 18,.cancel 0 0,.cycle 8,.cycle 18,.insert 3 .negative,.cycle 10,.cycle 14,.exposeCycle
   1,.cycle 27,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 13,.cycle 17,.exposeCycle 1,.cycle 27,.cycle
   11,.cycle 13,.exposeCycle 1,.cycle 27,.cycle 15,.cycle 14,.exposeCycle 1,.cycle 27,.cycle
   14,.cycle 15,.braid 0 0 0,.cycle 13,.cycle 12,.exposeCycle 1,.cycle 27,.cycle 16,.cycle
   13,.braid 0 0 0,.cycle 15,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 11,.exposeCycle
   1,.cycle 27,.cycle 17,.cycle 12,.braid 0 0 0,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 27,.cycle
   14,.cycle 11,.insert 1 .negative,.cycle 19,.cycle 12,.insert 2 .negative,.cycle 20,.cycle
   13,.insert 3 .negative,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 33,.cycle 25,.cycle
   10,.exposeCycle 1,.cycle 33,.cycle 24,.cycle 11,.braid 0 0 0,.cycle 23,.cycle 5,.braid 0 0
   0,.cycle 29,.cycle 4,.exposeCycle 1,.cycle 33,.cycle 30,.cycle 7,.exposeCycle 1,.cycle 33,.cycle
   27,.cycle 5,.braid 0 0 0,.cycle 29,.cycle 8,.cancel 0 0,.cycle 24,.cycle 7,.cancel 0 0,.cycle
   23,.cycle 7,.insert 3 .negative,.cycle 25,.cycle 3,.cancel 0 0,.cycle 27,.cycle 2,.cancel 0
   0,.cycle 26,.cycle 1,.cancel 0 0,.cycle 25,.cancel 0 0,.cycle 24,.insert 0 .negative,.cycle
   2,.cycle 25,.insert 1 .negative,.cycle 3,.cycle 26,.insert 2 .negative,.cycle 4,.cycle
   27,.insert 3 .negative,.cycle 5,.cycle 28,.cycle 27,.exposeCycle 1,.cycle 31,.cycle 5,.cycle
   28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 29,.braid 0 0 0,.cycle 3,.cycle 22,.braid 0 0
   0,.cycle 10,.cycle 21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 20,.exposeCycle 1,.cycle
   31,.cycle 12,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 22,.braid 0 0 0,.cycle 10,.cycle
   21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle
   24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 22,.braid 0 0 0,.cycle 10,.cycle 26,.cancel 0
   0,.cycle 4,.cycle 25,.cancel 0 0,.cycle 3,.cycle 24,.cancel 0 0,.cycle 2,.cycle 19,.exposeCycle
   1,.cycle 25,.cycle 7,.cycle 20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 21,.braid 0 0 0,.cycle
   5,.cycle 18,.braid 0 0 0,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle
   21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle
   18,.braid 0 0 0,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 16,.braid 0 0
   0,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 19,.exposeCycle 1,.cycle
   25,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle
   18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 10,.braid 0 0 0,.cycle 16,.cycle 9,.exposeCycle
   1,.cycle 25,.cycle 17,.cycle 8,.exposeCycle 1,.cycle 25,.cycle 18,.cycle 12,.exposeCycle
   1,.cycle 25,.cycle 14,.cycle 10,.braid 0 0 0,.cycle 16,.cycle 9,.exposeCycle 1,.cycle 25,.cycle
   17,.cycle 13,.exposeCycle 1,.cycle 25,.cycle 13,.cycle 12,.exposeCycle 1,.cycle 25,.cycle
   14,.cycle 10,.braid 0 0 0,.cycle 16,.cycle 14,.cancel 0 0,.cycle 10,.cycle 13,.cancel 0 0,.cycle
   9,.cycle 12,.cancel 0 0,.cycle 8,.cycle 7,.exposeCycle 1,.cycle 19,.cycle 13,.cycle 8,.braid 0 0
   0,.cycle 12,.cycle 10,.exposeCycle 1,.cycle 19,.cycle 10,.cycle 6,.exposeCycle 1,.cycle
   19,.cycle 14,.cycle 5,.exposeCycle 1,.cycle 19,.cycle 15,.cycle 7,.exposeCycle 1,.cycle
   19,.cycle 13,.cycle 8,.braid 0 0 0,.cycle 12,.cycle 6,.braid 0 0 0,.cycle 14,.cycle
   8,.exposeCycle 1,.cycle 19,.cycle 12,.cycle 4,.exposeCycle 1,.cycle 19,.cycle 16,.cycle
   5,.exposeCycle 1,.cycle 19,.cycle 15,.cycle 6,.braid 0 0 0,.cycle 14,.cycle 3,.cancel 0 0,.cycle
   15,.cycle 2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0]]

private def replay15 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle
   2, .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 5, .braid 0 1 1, .cycle 10,
   .cancel 0 2]]

private def replay16 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2,
   .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 5, .braid 0 1 1, .cycle 10, .cancel 0 2]]

private def replay17 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6, .cycle 5, .braid 0 0 0, .cycle 11, .braid 1 1 1, .cycle 2, .braid 1 2
   6, .cycle 1, .braid 0 0 6], .trim 1 true]

private def replay18 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .braid 2 2 2,
   .cycle 4, .braid 0 0 4, .cycle 5, .braid 0 1 1, .cycle 10, .cancel 0 2]]

private def replay19 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .braid 2 2 2, .cycle 4, .braid 0 0 4,
   .cycle 5, .braid 0 1 1, .cycle 10, .cancel 0 2]]

private def replay20 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 11, .braid 1 1 1, .cycle 2, .braid 1 2 6, .cycle 1,
   .braid 0 0 6], .trim 1 true]

private def replay21 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]

private def replay22 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]

private def replay23 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle
   2, .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 12, .braid 0 0 0], .trim 1
   true]

private def replay24 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2,
   .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay25 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 12, .cancel 0 2]]

private def replay26 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11, .cancel 0 3]]

private def replay27 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay28 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5], .flype 0 2 4 true, .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 1,
   .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay29 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 4 true, .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 1, .exposeCycle 2, .cycle 1,
   .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay30 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
   2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay31 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1,
   .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay32 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
   0 0 0], .trim 1 true]

private def replay33 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0
   8], .trim 1 true]

private def replay34 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .negative,.cycle
   13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 2,.exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle
   1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .positive,.cycle 13, .cycle 3,.exposeCycle 1,.cycle 14,
   .cycle 1,.cancel 0 0, .exposeCycle 1,.cycle 12, .cycle 1,.exposeCycle 1,.cycle 12,.cycle
   1,.insert 2 .positive,.cycle 14,.cycle 2,.insert 3 .positive,.cycle 15, .cycle 17,.insert 0
   .positive,.cycle 2,.cycle 18,.insert 1 .positive,.cycle 3,.cycle 19,.insert 2 .positive,.cycle
   4,.cycle 20,.insert 3 .positive,.cycle 5,.cycle 21,.insert 4 .positive,.cycle 6,.cycle 22,.cycle
   21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle
   23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0 0,.cycle 3,.cycle 21,.insert 1
   .positive,.cycle 8,.cycle 22,.insert 2 .positive,.cycle 9,.cycle 23,.insert 3 .positive,.cycle
   10,.cycle 24,.insert 4 .positive,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle
   20,.braid 0 0 0,.cycle 15,.cycle 18,.braid 0 0 0,.cycle 17,.cycle 17,.exposeCycle 1,.cycle
   34,.cycle 18,.cycle 22,.exposeCycle 1,.cycle 34,.cycle 13,.cycle 23,.exposeCycle 1,.cycle
   34,.cycle 12,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle 21,.exposeCycle 1,.cycle
   34,.cycle 14,.cycle 22,.exposeCycle 1,.cycle 34,.cycle 13,.cycle 18,.braid 0 0 0,.cycle
   17,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle 21,.exposeCycle 1,.cycle 34,.cycle
   14,.cycle 17,.insert 1 .positive,.cycle 20,.cycle 18,.insert 2 .positive,.cycle 21,.cycle
   19,.insert 3 .positive,.cycle 22,.cycle 20,.insert 4 .positive,.cycle 23,.cycle 16,.insert 1
   .positive,.cycle 29,.cycle 17,.insert 2 .positive,.cycle 30,.cycle 18,.insert 3 .positive,.cycle
   31,.cycle 19,.insert 4 .positive,.cycle 32,.cycle 14,.exposeCycle 1,.cycle 50,.cycle 37,.cycle
   15,.exposeCycle 1,.cycle 50,.cycle 36,.cycle 16,.braid 0 0 0,.cycle 35,.cycle 18,.exposeCycle
   1,.cycle 50,.cycle 33,.cycle 13,.exposeCycle 1,.cycle 50,.cycle 38,.cycle 14,.exposeCycle
   1,.cycle 50,.cycle 37,.cycle 15,.exposeCycle 1,.cycle 50,.cycle 36,.cycle 16,.braid 0 0 0,.cycle
   35,.cycle 12,.exposeCycle 1,.cycle 50,.cycle 39,.cycle 11,.exposeCycle 1,.cycle 50,.cycle
   40,.cycle 13,.exposeCycle 1,.cycle 50,.cycle 38,.cycle 14,.braid 0 0 0,.cycle 37,.cycle
   12,.braid 0 0 0,.cycle 39,.cycle 10,.braid 0 0 0,.cycle 41,.cycle 12,.exposeCycle 1,.cycle
   50,.cycle 39,.cycle 14,.exposeCycle 1,.cycle 50,.cycle 37,.cycle 16,.exposeCycle 1,.cycle
   50,.cycle 35,.cycle 15,.exposeCycle 1,.cycle 50,.cycle 36,.cycle 13,.exposeCycle 1,.cycle
   50,.cycle 38,.cycle 14,.exposeCycle 1,.cycle 50,.cycle 37,.cycle 9,.exposeCycle 1,.cycle
   50,.cycle 42,.cycle 10,.braid 0 0 0,.cycle 41,.cycle 12,.exposeCycle 1,.cycle 50,.cycle
   39,.cycle 13,.exposeCycle 1,.cycle 50,.cycle 38,.cycle 8,.exposeCycle 1,.cycle 50,.cycle
   43,.cycle 9,.exposeCycle 1,.cycle 50,.cycle 42,.cycle 10,.braid 0 0 0,.cycle 41,.cycle
   12,.exposeCycle 1,.cycle 50,.cycle 39,.cycle 7,.exposeCycle 1,.cycle 50,.cycle 44,.cycle
   6,.exposeCycle 1,.cycle 50,.cycle 45,.cycle 5,.exposeCycle 1,.cycle 50,.cycle 46,.cycle
   8,.exposeCycle 1,.cycle 50,.cycle 43,.cycle 9,.braid 0 0 0,.cycle 42,.cycle 7,.braid 0 0
   0,.cycle 44,.cycle 11,.exposeCycle 1,.cycle 50,.cycle 40,.cycle 9,.exposeCycle 1,.cycle
   50,.cycle 42,.cycle 10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 6,.exposeCycle 1,.cycle
   50,.cycle 45,.cycle 7,.braid 0 0 0,.cycle 44,.cycle 9,.exposeCycle 1,.cycle 50,.cycle 42,.cycle
   4,.cancel 0 0,.cycle 45,.cycle 3,.cancel 0 0,.cycle 44,.cycle 2,.cancel 0 0,.cycle 43,.cycle
   1,.cancel 0 0,.cycle 42,.cancel 0 0,.cycle 41,.insert 0 .positive,.cycle 2,.cycle 42,.insert 1
   .positive,.cycle 3,.cycle 43,.insert 2 .positive,.cycle 4,.cycle 44,.insert 3 .positive,.cycle
   5,.cycle 45,.insert 4 .positive,.cycle 6,.cycle 46,.cycle 45,.exposeCycle 1,.cycle 50,.cycle
   6,.cycle 46,.exposeCycle 1,.cycle 50,.cycle 5,.cycle 47,.braid 0 0 0,.cycle 4,.cycle
   49,.exposeCycle 1,.cycle 50,.cycle 2,.cycle 39,.braid 0 0 0,.cycle 12,.cycle 38,.exposeCycle
   1,.cycle 50,.cycle 13,.cycle 37,.exposeCycle 1,.cycle 50,.cycle 14,.cycle 36,.exposeCycle
   1,.cycle 50,.cycle 15,.cycle 41,.exposeCycle 1,.cycle 50,.cycle 10,.cycle 39,.braid 0 0 0,.cycle
   12,.cycle 38,.exposeCycle 1,.cycle 50,.cycle 13,.cycle 37,.exposeCycle 1,.cycle 50,.cycle
   14,.cycle 42,.exposeCycle 1,.cycle 50,.cycle 9,.cycle 41,.exposeCycle 1,.cycle 50,.cycle
   10,.cycle 39,.braid 0 0 0,.cycle 12,.cycle 38,.exposeCycle 1,.cycle 50,.cycle 13,.cycle
   43,.exposeCycle 1,.cycle 50,.cycle 8,.cycle 42,.exposeCycle 1,.cycle 50,.cycle 9,.cycle
   41,.exposeCycle 1,.cycle 50,.cycle 10,.cycle 39,.braid 0 0 0,.cycle 12,.cycle 44,.cancel 0
   0,.cycle 5,.cycle 43,.cancel 0 0,.cycle 4,.cycle 42,.cancel 0 0,.cycle 3,.cycle 41,.cancel 0
   0,.cycle 2,.cycle 33,.braid 0 0 0,.cycle 10,.cycle 35,.cancel 0 0,.cycle 6,.cycle 34,.cancel 0
   0,.cycle 5,.cycle 34,.insert 1 .positive,.cycle 7,.cycle 35,.insert 2 .positive,.cycle 8,.cycle
   36,.insert 3 .positive,.cycle 9,.cycle 37,.insert 4 .positive,.cycle 10,.cycle 27,.braid 0 0
   0,.cycle 20,.cycle 26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 25,.exposeCycle 1,.cycle
   46,.cycle 22,.cycle 24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle 29,.exposeCycle 1,.cycle
   46,.cycle 18,.cycle 27,.braid 0 0 0,.cycle 20,.cycle 26,.exposeCycle 1,.cycle 46,.cycle
   21,.cycle 25,.exposeCycle 1,.cycle 46,.cycle 22,.cycle 30,.exposeCycle 1,.cycle 46,.cycle
   17,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle 27,.braid 0 0 0,.cycle 20,.cycle
   26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 31,.exposeCycle 1,.cycle 46,.cycle 16,.cycle
   30,.exposeCycle 1,.cycle 46,.cycle 17,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle
   27,.braid 0 0 0,.cycle 20,.cycle 32,.cancel 0 0,.cycle 13,.cycle 31,.cancel 0 0,.cycle 12,.cycle
   30,.cancel 0 0,.cycle 11,.cycle 29,.cancel 0 0,.cycle 10,.cycle 18,.braid 0 0 0,.cycle 21,.cycle
   17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle 16,.exposeCycle 1,.cycle 38,.cycle 23,.cycle
   15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 20,.exposeCycle 1,.cycle 38,.cycle 19,.cycle
   18,.braid 0 0 0,.cycle 21,.cycle 17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle 16,.exposeCycle
   1,.cycle 38,.cycle 23,.cycle 21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 20,.exposeCycle
   1,.cycle 38,.cycle 19,.cycle 18,.braid 0 0 0,.cycle 21,.cycle 17,.exposeCycle 1,.cycle 38,.cycle
   22,.cycle 22,.exposeCycle 1,.cycle 38,.cycle 17,.cycle 21,.exposeCycle 1,.cycle 38,.cycle
   18,.cycle 20,.exposeCycle 1,.cycle 38,.cycle 19,.cycle 18,.braid 0 0 0,.cycle 21,.cycle
   23,.cancel 0 0,.cycle 14,.cycle 22,.cancel 0 0,.cycle 13,.cycle 21,.cancel 0 0,.cycle 12,.cycle
   20,.cancel 0 0,.cycle 11,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.braid 0 0
   0,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 18,.exposeCycle 1,.cycle
   30,.cycle 13,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle
   30,.cycle 17,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 30,.cycle
   14,.cycle 9,.braid 0 0 0,.cycle 22,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle
   11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 9,.braid 0 0 0,.cycle 22,.cycle 12,.cancel 0
   0,.cycle 17,.cycle 11,.cancel 0 0,.cycle 16,.cycle 10,.cancel 0 0,.cycle 15,.cycle 10,.insert 2
   .positive,.cycle 17,.cycle 11,.insert 3 .positive,.cycle 18,.cycle 12,.insert 4 .positive,.cycle
   19,.cycle 7,.exposeCycle 1,.cycle 30,.cycle 24,.cycle 8,.braid 0 0 0,.cycle 23,.cycle 6,.braid 0
   0 0,.cycle 25,.cycle 5,.exposeCycle 1,.cycle 30,.cycle 26,.cycle 10,.exposeCycle 1,.cycle
   30,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 8,.exposeCycle 1,.cycle
   30,.cycle 23,.cycle 9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle 10,.exposeCycle 1,.cycle
   30,.cycle 21,.cycle 6,.braid 0 0 0,.cycle 25,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle
   9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle 4,.cancel 0 0,.cycle 25,.cycle 3,.cancel 0 0,.cycle
   24,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle 2], .trim 20
   true, .fixed 4 [.cycle 1,.cycle 18,.cancel 0 0,.cycle 18,.insert 3 .negative,.cycle 2,.cycle
   19,.insert 2 .negative,.cycle 3,.cycle 20,.insert 1 .negative,.cycle 4,.cycle 21,.insert 0
   .negative,.cycle 5,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 22,.braid 0 0
   0,.cycle 4,.cycle 24,.exposeCycle 1,.cycle 25,.cycle 2,.cycle 20,.cancel 0 0,.cycle 4,.cycle
   23,.insert 3 .negative,.cycle 3,.cycle 24,.insert 2 .negative,.cycle 4,.cycle 25,.insert 1
   .negative,.cycle 5,.cycle 26,.insert 0 .negative,.cycle 6,.cycle 22,.exposeCycle 1,.cycle
   31,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.braid 0 0 0,.cycle 8,.cycle
   21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 22,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle
   1,.cycle 31,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle
   10,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 19,.cancel 0 0,.cycle 11,.cycle 18,.cancel
   0 0,.cycle 10,.cycle 17,.cancel 0 0,.cycle 9,.cycle 12,.cancel 0 0,.cycle 12,.cycle 15,.insert 3
   .negative,.cycle 11,.cycle 16,.insert 2 .negative,.cycle 12,.cycle 17,.insert 1 .negative,.cycle
   13,.cycle 18,.insert 0 .negative,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 31,.cycle 18,.cycle
   15,.exposeCycle 1,.cycle 31,.cycle 17,.cycle 16,.braid 0 0 0,.cycle 16,.cycle 13,.exposeCycle
   1,.cycle 31,.cycle 19,.cycle 14,.braid 0 0 0,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 31,.cycle
   16,.cycle 12,.braid 0 0 0,.cycle 20,.cycle 14,.exposeCycle 1,.cycle 31,.cycle 18,.cycle
   15,.exposeCycle 1,.cycle 31,.cycle 17,.cycle 11,.cancel 0 0,.cycle 19,.cycle 14,.insert 3
   .negative,.cycle 18,.cycle 15,.insert 2 .negative,.cycle 19,.cycle 16,.insert 1 .negative,.cycle
   20,.cycle 17,.insert 0 .negative,.cycle 21,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle
   14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 15,.braid 0 0 0,.cycle 23,.cycle 12,.exposeCycle
   1,.cycle 37,.cycle 26,.cycle 13,.braid 0 0 0,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 37,.cycle
   23,.cycle 11,.braid 0 0 0,.cycle 27,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle
   14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle
   11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle 12,.braid 0 0 0,.cycle 26,.cycle 9,.exposeCycle
   1,.cycle 37,.cycle 29,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 12,.exposeCycle 1,.cycle 37,.cycle
   26,.cycle 8,.cancel 0 0,.cycle 28,.cycle 7,.cancel 0 0,.cycle 27,.cycle 9,.insert 1
   .negative,.cycle 27,.cycle 7,.braid 0 0 0,.cycle 29,.cycle 3,.cancel 0 0,.cycle 31,.cycle
   2,.cancel 0 0,.cycle 30,.cycle 1,.cancel 0 0,.cycle 29,.cancel 0 0,.cycle 28,.insert 3
   .negative,.cycle 2,.cycle 29,.insert 2 .negative,.cycle 3,.cycle 30,.insert 1 .negative,.cycle
   4,.cycle 31,.insert 0 .negative,.cycle 5,.cycle 32,.cycle 31,.braid 0 0 0,.cycle 5,.cycle
   33,.exposeCycle 1,.cycle 35,.cycle 3,.cycle 34,.exposeCycle 1,.cycle 35,.cycle 2,.cycle
   30,.cancel 0 0,.cycle 4,.cycle 29,.cancel 0 0,.cycle 3,.cycle 28,.cancel 0 0,.cycle 2,.cycle
   27,.cancel 0 0,.cycle 1,.cycle 27,.insert 0 .negative,.cycle 3,.cycle 23,.exposeCycle 1,.cycle
   29,.cycle 7,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle
   22,.cancel 0 0,.cycle 6,.cycle 21,.cancel 0 0,.cycle 5,.cycle 20,.cancel 0 0,.cycle 4,.cycle
   19,.cancel 0 0,.cycle 3,.cycle 19,.insert 0 .negative,.cycle 5,.cycle 15,.cancel 0 0,.cycle
   7,.cycle 14,.cancel 0 0,.cycle 6,.cycle 13,.cancel 0 0,.cycle 5,.cycle 12,.cancel 0 0,.cycle
   4,.cycle 12,.insert 0 .negative,.cycle 6,.cycle 8,.exposeCycle 1,.cycle 17,.cycle 10,.cycle
   9,.braid 0 0 0,.cycle 9,.cycle 11,.exposeCycle 1,.cycle 17,.cycle 7,.cycle 7,.braid 0 0 0,.cycle
   11,.cycle 9,.exposeCycle 1,.cycle 17,.cycle 9,.cycle 10,.exposeCycle 1,.cycle 17,.cycle 8,.cycle
   6,.exposeCycle 1,.cycle 17,.cycle 12,.cycle 5,.exposeCycle 1,.cycle 17,.cycle 13,.cycle 7,.braid
   0 0 0,.cycle 11,.cycle 9,.exposeCycle 1,.cycle 17,.cycle 9,.cycle 6,.exposeCycle 1,.cycle
   17,.cycle 12,.cycle 7,.braid 0 0 0,.cycle 11,.cycle 4,.exposeCycle 1,.cycle 17,.cycle 14,.cycle
   5,.braid 0 0 0,.cycle 13,.cycle 7,.exposeCycle 1,.cycle 17,.cycle 11,.cycle 3,.cancel 0 0,.cycle
   13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]

private def replay35 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.cycle 2,.insert 2 .negative,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 1,.cycle 2,.insert 3 .negative,.cycle 13,.braid 0 0 0, .cycle 9,.cycle 2,.insert 2
   .negative,.cycle 15,.braid 0 0 0, .cycle 7,.exposeCycle 1,.cycle 16, .cycle 14,.cycle 1,.braid 0
   0 0,.cycle 16, .cycle 14,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle
   4,.insert 2 .negative,.cycle 15,.cycle 5,.insert 1 .negative,.cycle 16,.cycle 3,.braid 0 0
   0,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.exposeCycle 1,.cycle 20,.cycle
   18,.exposeCycle 1,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 20, .cycle 21,.insert 4
   .negative,.cycle 2,.cycle 22,.insert 3 .negative,.cycle 3,.cycle 23,.insert 2 .negative,.cycle
   4,.cycle 24,.insert 1 .negative,.cycle 5,.cycle 25,.insert 0 .negative,.cycle 6,.cycle 26,.cycle
   25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle
   27,.braid 0 0 0,.cycle 4,.cycle 29,.exposeCycle 1,.cycle 30,.cycle 2,.cycle 24,.exposeCycle
   1,.cycle 30,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 26,.exposeCycle 1,.cycle
   30,.cycle 5,.cycle 27,.braid 0 0 0,.cycle 4,.cycle 23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle
   24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 25,.braid 0 0 0,.cycle 6,.cycle 27,.exposeCycle
   1,.cycle 30,.cycle 4,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 23,.exposeCycle 1,.cycle
   30,.cycle 8,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 25,.braid 0 0 0,.cycle 6,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle
   23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 24,.braid 0 0 0,.cycle 7,.cycle 26,.insert 4
   .negative,.cycle 7,.cycle 27,.insert 3 .negative,.cycle 8,.cycle 28,.insert 2 .negative,.cycle
   9,.cycle 29,.insert 1 .negative,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle
   26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle 27,.exposeCycle 1,.cycle 38,.cycle 12,.cycle
   24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle
   23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 21,.braid 0 0 0,.cycle 18,.cycle 23,.braid 0 0
   0,.cycle 16,.cycle 25,.braid 0 0 0,.cycle 14,.cycle 27,.braid 0 0 0,.cycle 12,.cycle
   26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle
   25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle 22,.exposeCycle 1,.cycle 38,.cycle 17,.cycle
   23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle
   19,.braid 0 0 0,.cycle 20,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 21,.exposeCycle
   1,.cycle 38,.cycle 18,.cycle 19,.braid 0 0 0,.cycle 20,.cycle 22,.exposeCycle 1,.cycle 38,.cycle
   17,.cycle 21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 23,.exposeCycle 1,.cycle 38,.cycle
   16,.cycle 22,.exposeCycle 1,.cycle 38,.cycle 17,.cycle 17,.braid 0 0 0,.cycle 22,.cycle
   19,.exposeCycle 1,.cycle 38,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 38,.cycle 19,.cycle
   21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 22,.insert 4 .negative,.cycle 19,.cycle 23,.insert
   3 .negative,.cycle 20,.cycle 24,.insert 2 .negative,.cycle 21,.cycle 25,.insert 1
   .negative,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 46,.cycle 26,.cycle 22,.exposeCycle 1,.cycle
   46,.cycle 25,.cycle 23,.exposeCycle 1,.cycle 46,.cycle 24,.cycle 20,.exposeCycle 1,.cycle
   46,.cycle 27,.cycle 21,.exposeCycle 1,.cycle 46,.cycle 26,.cycle 19,.exposeCycle 1,.cycle
   46,.cycle 28,.cycle 17,.braid 0 0 0,.cycle 30,.cycle 19,.braid 0 0 0,.cycle 28,.cycle 21,.braid
   0 0 0,.cycle 26,.cycle 23,.braid 0 0 0,.cycle 24,.cycle 22,.exposeCycle 1,.cycle 46,.cycle
   25,.cycle 20,.exposeCycle 1,.cycle 46,.cycle 27,.cycle 21,.exposeCycle 1,.cycle 46,.cycle
   26,.cycle 18,.exposeCycle 1,.cycle 46,.cycle 29,.cycle 19,.exposeCycle 1,.cycle 46,.cycle
   28,.cycle 20,.exposeCycle 1,.cycle 46,.cycle 27,.cycle 15,.braid 0 0 0,.cycle 32,.cycle
   14,.exposeCycle 1,.cycle 46,.cycle 33,.cycle 17,.exposeCycle 1,.cycle 46,.cycle 30,.cycle
   15,.braid 0 0 0,.cycle 32,.cycle 18,.exposeCycle 1,.cycle 46,.cycle 29,.cycle 17,.exposeCycle
   1,.cycle 46,.cycle 30,.cycle 19,.exposeCycle 1,.cycle 46,.cycle 28,.cycle 18,.exposeCycle
   1,.cycle 46,.cycle 29,.cycle 13,.braid 0 0 0,.cycle 34,.cycle 15,.exposeCycle 1,.cycle 46,.cycle
   32,.cycle 16,.exposeCycle 1,.cycle 46,.cycle 31,.cycle 17,.exposeCycle 1,.cycle 46,.cycle
   30,.cycle 12,.exposeCycle 1,.cycle 46,.cycle 35,.cycle 11,.exposeCycle 1,.cycle 46,.cycle
   36,.cycle 10,.exposeCycle 1,.cycle 46,.cycle 37,.cycle 13,.braid 0 0 0,.cycle 34,.cycle
   12,.exposeCycle 1,.cycle 46,.cycle 35,.cycle 15,.exposeCycle 1,.cycle 46,.cycle 32,.cycle
   16,.exposeCycle 1,.cycle 46,.cycle 31,.cycle 13,.braid 0 0 0,.cycle 34,.cycle 15,.exposeCycle
   1,.cycle 46,.cycle 32,.cycle 11,.braid 0 0 0,.cycle 36,.cycle 13,.exposeCycle 1,.cycle 46,.cycle
   34,.cycle 14,.exposeCycle 1,.cycle 46,.cycle 33,.cycle 9,.braid 0 0 0,.cycle 38,.cycle
   8,.exposeCycle 1,.cycle 46,.cycle 39,.cycle 7,.exposeCycle 1,.cycle 46,.cycle 40,.cycle
   6,.exposeCycle 1,.cycle 46,.cycle 41,.cycle 11,.exposeCycle 1,.cycle 46,.cycle 36,.cycle
   9,.braid 0 0 0,.cycle 38,.cycle 8,.exposeCycle 1,.cycle 46,.cycle 39,.cycle 12,.exposeCycle
   1,.cycle 46,.cycle 35,.cycle 11,.exposeCycle 1,.cycle 46,.cycle 36,.cycle 9,.braid 0 0 0,.cycle
   38,.cycle 13,.exposeCycle 1,.cycle 46,.cycle 34,.cycle 12,.exposeCycle 1,.cycle 46,.cycle
   35,.cycle 11,.exposeCycle 1,.cycle 46,.cycle 36,.cycle 7,.braid 0 0 0,.cycle 40,.cycle
   9,.exposeCycle 1,.cycle 46,.cycle 38,.cycle 10,.exposeCycle 1,.cycle 46,.cycle 37,.cycle
   5,.braid 0 0 0,.cycle 42,.cycle 7,.exposeCycle 1,.cycle 46,.cycle 40,.cycle 8,.exposeCycle
   1,.cycle 46,.cycle 39,.cycle 9,.exposeCycle 1,.cycle 46,.cycle 38,.cycle 4,.cancel 0 0,.cycle
   41,.cycle 3,.cancel 0 0,.cycle 40,.cycle 2,.cancel 0 0,.cycle 39,.cycle 1,.cancel 0 0,.cycle
   38,.cancel 0 0,.cycle 37,.insert 4 .negative,.cycle 2,.cycle 38,.insert 3 .negative,.cycle
   3,.cycle 39,.insert 2 .negative,.cycle 4,.cycle 40,.insert 1 .negative,.cycle 5,.cycle
   41,.insert 0 .negative,.cycle 6,.cycle 42,.cycle 41,.exposeCycle 1,.cycle 46,.cycle 6,.cycle
   42,.braid 0 0 0,.cycle 5,.cycle 44,.exposeCycle 1,.cycle 46,.cycle 3,.cycle 45,.exposeCycle
   1,.cycle 46,.cycle 2,.cycle 40,.exposeCycle 1,.cycle 46,.cycle 7,.cycle 41,.exposeCycle 1,.cycle
   46,.cycle 6,.cycle 42,.braid 0 0 0,.cycle 5,.cycle 44,.exposeCycle 1,.cycle 46,.cycle 3,.cycle
   39,.exposeCycle 1,.cycle 46,.cycle 8,.cycle 40,.braid 0 0 0,.cycle 7,.cycle 42,.exposeCycle
   1,.cycle 46,.cycle 5,.cycle 43,.exposeCycle 1,.cycle 46,.cycle 4,.cycle 38,.exposeCycle 1,.cycle
   46,.cycle 9,.cycle 39,.exposeCycle 1,.cycle 46,.cycle 8,.cycle 40,.braid 0 0 0,.cycle 7,.cycle
   42,.exposeCycle 1,.cycle 46,.cycle 5,.cycle 37,.exposeCycle 1,.cycle 46,.cycle 10,.cycle
   38,.exposeCycle 1,.cycle 46,.cycle 9,.cycle 39,.braid 0 0 0,.cycle 8,.cycle 41,.exposeCycle
   1,.cycle 46,.cycle 6,.cycle 36,.cancel 0 0,.cycle 9,.cycle 35,.cancel 0 0,.cycle 8,.cycle
   34,.cancel 0 0,.cycle 7,.cycle 33,.cancel 0 0,.cycle 6,.cycle 27,.cancel 0 0,.cycle 10,.cycle
   26,.cancel 0 0,.cycle 9,.cycle 29,.insert 3 .negative,.cycle 8,.cycle 30,.insert 2
   .negative,.cycle 9,.cycle 31,.insert 1 .negative,.cycle 10,.cycle 32,.insert 0 .negative,.cycle
   11,.cycle 28,.exposeCycle 1,.cycle 42,.cycle 15,.cycle 29,.exposeCycle 1,.cycle 42,.cycle
   14,.cycle 30,.braid 0 0 0,.cycle 13,.cycle 27,.exposeCycle 1,.cycle 42,.cycle 16,.cycle
   28,.braid 0 0 0,.cycle 15,.cycle 30,.exposeCycle 1,.cycle 42,.cycle 13,.cycle 26,.braid 0 0
   0,.cycle 17,.cycle 28,.exposeCycle 1,.cycle 42,.cycle 15,.cycle 29,.exposeCycle 1,.cycle
   42,.cycle 14,.cycle 24,.cancel 0 0,.cycle 17,.cycle 23,.cancel 0 0,.cycle 16,.cycle 22,.cancel 0
   0,.cycle 15,.cycle 21,.cancel 0 0,.cycle 14,.cycle 15,.cancel 0 0,.cycle 18,.cycle 14,.cancel 0
   0,.cycle 17,.cycle 17,.insert 3 .negative,.cycle 16,.cycle 18,.insert 2 .negative,.cycle
   17,.cycle 19,.insert 1 .negative,.cycle 18,.cycle 20,.insert 0 .negative,.cycle 19,.cycle
   16,.exposeCycle 1,.cycle 38,.cycle 23,.cycle 17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle
   18,.braid 0 0 0,.cycle 21,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 16,.braid 0 0
   0,.cycle 23,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 14,.braid 0 0 0,.cycle 25,.cycle
   16,.exposeCycle 1,.cycle 38,.cycle 23,.cycle 17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle
   12,.braid 0 0 0,.cycle 27,.cycle 11,.exposeCycle 1,.cycle 38,.cycle 28,.cycle 14,.exposeCycle
   1,.cycle 38,.cycle 25,.cycle 12,.braid 0 0 0,.cycle 27,.cycle 15,.exposeCycle 1,.cycle 38,.cycle
   24,.cycle 14,.exposeCycle 1,.cycle 38,.cycle 25,.cycle 16,.exposeCycle 1,.cycle 38,.cycle
   23,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 10,.braid 0 0 0,.cycle 29,.cycle
   12,.exposeCycle 1,.cycle 38,.cycle 27,.cycle 13,.exposeCycle 1,.cycle 38,.cycle 26,.cycle
   14,.exposeCycle 1,.cycle 38,.cycle 25,.cycle 9,.cancel 0 0,.cycle 28,.cycle 8,.cancel 0 0,.cycle
   27,.cycle 11,.insert 2 .negative,.cycle 26,.cycle 12,.insert 1 .negative,.cycle 27,.cycle
   10,.exposeCycle 1,.cycle 38,.cycle 29,.cycle 8,.braid 0 0 0,.cycle 31,.cycle 10,.braid 0 0
   0,.cycle 29,.cycle 9,.exposeCycle 1,.cycle 38,.cycle 30,.cycle 4,.cancel 0 0,.cycle 33,.cycle
   3,.cancel 0 0,.cycle 32,.cycle 2,.cancel 0 0,.cycle 31,.cycle 1,.cancel 0 0,.cycle 30,.cancel 0
   0,.cycle 5,.braid 0 0 0,.cycle 2], .trim 28 false, .fixed 4 [.cycle 1,.cycle 26,.cancel 0
   0,.cycle 26,.insert 0 .positive,.cycle 2,.cycle 27,.insert 1 .positive,.cycle 3,.cycle
   28,.insert 2 .positive,.cycle 4,.cycle 29,.insert 3 .positive,.cycle 5,.cycle 30,.cycle
   26,.braid 0 0 0,.cycle 8,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle 28,.exposeCycle
   1,.cycle 33,.cycle 6,.cycle 26,.braid 0 0 0,.cycle 8,.cycle 29,.cancel 0 0,.cycle 3,.cycle
   28,.cancel 0 0,.cycle 2,.cycle 27,.cancel 0 0,.cycle 1,.cycle 27,.insert 2 .positive,.cycle
   3,.cycle 28,.insert 3 .positive,.cycle 4,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle
   25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle 26,.braid 0 0 0,.cycle 6,.cycle 23,.exposeCycle
   1,.cycle 31,.cycle 9,.cycle 24,.braid 0 0 0,.cycle 8,.cycle 26,.exposeCycle 1,.cycle 31,.cycle
   6,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 31,.cycle
   9,.cycle 24,.braid 0 0 0,.cycle 8,.cycle 21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 22,.braid
   0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 20,.exposeCycle 1,.cycle
   31,.cycle 12,.cycle 21,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
   19,.cancel 0 0,.cycle 11,.cycle 19,.insert 0 .positive,.cycle 13,.cycle 20,.insert 1
   .positive,.cycle 14,.cycle 21,.insert 2 .positive,.cycle 15,.cycle 22,.insert 3 .positive,.cycle
   16,.cycle 14,.braid 0 0 0,.cycle 24,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle
   12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle
   14,.braid 0 0 0,.cycle 24,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle 17,.exposeCycle
   1,.cycle 37,.cycle 21,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle 14,.braid 0 0 0,.cycle
   24,.cycle 18,.cancel 0 0,.cycle 18,.cycle 17,.cancel 0 0,.cycle 17,.cycle 16,.cancel 0 0,.cycle
   16,.cycle 11,.cancel 0 0,.cycle 19,.cycle 11,.insert 0 .positive,.cycle 21,.cycle 12,.insert 1
   .positive,.cycle 22,.cycle 13,.insert 2 .positive,.cycle 23,.cycle 14,.insert 3 .positive,.cycle
   24,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 37,.cycle 33,.cycle
   4,.exposeCycle 1,.cycle 37,.cycle 34,.cycle 8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.braid
   0 0 0,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 37,.cycle 33,.cycle 9,.exposeCycle 1,.cycle
   37,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.braid 0 0 0,.cycle 32,.cycle
   10,.cancel 0 0,.cycle 26,.cycle 9,.cancel 0 0,.cycle 25,.cycle 8,.cancel 0 0,.cycle 24,.cycle
   3,.cancel 0 0,.cycle 27,.cycle 2,.cancel 0 0,.cycle 26,.cycle 1,.cancel 0 0,.cycle 25,.cancel 0
   0,.cycle 24,.insert 0 .positive,.cycle 2,.cycle 25,.insert 1 .positive,.cycle 3,.cycle
   26,.insert 2 .positive,.cycle 4,.cycle 27,.insert 3 .positive,.cycle 5,.cycle 28,.cycle
   27,.exposeCycle 1,.cycle 31,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle
   28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 29,.braid 0 0 0,.cycle 3,.cycle 27,.braid 0 0
   0,.cycle 5,.cycle 29,.exposeCycle 1,.cycle 31,.cycle 3,.cycle 25,.exposeCycle 1,.cycle 31,.cycle
   7,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 27,.braid 0 0 0,.cycle 5,.cycle
   24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 25,.braid 0 0 0,.cycle 7,.cycle 27,.exposeCycle
   1,.cycle 31,.cycle 5,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 31,.cycle
   7,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 31,.cycle
   10,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle 21,.braid
   0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.exposeCycle 1,.cycle
   31,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 15,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle
   1,.cycle 31,.cycle 18,.cycle 13,.exposeCycle 1,.cycle 31,.cycle 19,.cycle 17,.exposeCycle
   1,.cycle 31,.cycle 15,.cycle 15,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 31,.cycle
   18,.cycle 18,.exposeCycle 1,.cycle 31,.cycle 14,.cycle 17,.exposeCycle 1,.cycle 31,.cycle
   15,.cycle 15,.braid 0 0 0,.cycle 17,.cycle 19,.cancel 0 0,.cycle 11,.cycle 18,.cancel 0 0,.cycle
   10,.cycle 17,.cancel 0 0,.cycle 9,.cycle 16,.cancel 0 0,.cycle 8,.cycle 16,.insert 3
   .positive,.cycle 10,.cycle 12,.exposeCycle 1,.cycle 25,.cycle 14,.cycle 13,.exposeCycle 1,.cycle
   25,.cycle 13,.cycle 14,.braid 0 0 0,.cycle 12,.cycle 7,.braid 0 0 0,.cycle 19,.cycle
   6,.exposeCycle 1,.cycle 25,.cycle 20,.cycle 5,.exposeCycle 1,.cycle 25,.cycle 21,.cycle
   9,.exposeCycle 1,.cycle 25,.cycle 17,.cycle 7,.braid 0 0 0,.cycle 19,.cycle 6,.exposeCycle
   1,.cycle 25,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 25,.cycle 16,.cycle 9,.exposeCycle
   1,.cycle 25,.cycle 17,.cycle 7,.braid 0 0 0,.cycle 19,.cycle 11,.cancel 0 0,.cycle 13,.cycle
   10,.cancel 0 0,.cycle 12,.cycle 9,.cancel 0 0,.cycle 11,.cycle 8,.cancel 0 0,.cycle 10,.cycle
   8,.insert 3 .positive,.cycle 12,.cycle 4,.exposeCycle 1,.cycle 19,.cycle 16,.cycle
   5,.exposeCycle 1,.cycle 19,.cycle 15,.cycle 6,.braid 0 0 0,.cycle 14,.cycle 3,.cancel 0 0,.cycle
   15,.cycle 2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0]]

def replayTables32422_0 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 2, 3, 2, 1, 0, 2, 1, 2, 4, 3, 4], []),
   ([0, 0, 2, 2, 1, 0, 4, 3, 2, 1, 2, 4, 3], [([p 0,p 0,m 2,m 2,m 1,m 0,m 4,p 3,p 2,m 1,p 2,m 4,p 3], replay0),
     ([p 0,p 0,m 2,m 2,m 1,p 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3], replay1)]),
   ([0, 0, 2, 2, 1, 0, 3, 2, 1, 2, 4, 3, 4], [([p 0,p 0,m 2,m 2,m 1,m 0,p 3,p 2,m 1,p 2,m 4,p 3,m 4], replay2),
     ([p 0,p 0,m 2,m 2,m 1,p 0,p 3,m 2,p 1,m 2,m 4,p 3,m 4], replay3)]),
   ([0, 0, 2, 2, 1, 0, 2, 1, 4, 3, 2, 4, 3], [([p 0,p 0,p 2,p 2,m 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3], replay4)]),
   ([0, 0, 2, 2, 1, 0, 2, 1, 3, 2, 4, 3, 4], [([p 0,p 0,p 2,p 2,m 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,p 4], replay4)]),
   ([0, 0, 1, 0, 4, 3, 2, 4, 3, 2, 2, 1, 2], [([p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 4,m 3,p 2,p 2,m 1,p 2], replay5)])]

def replayCodes32422_0 : List (List Nat × List Nat) :=
  [([0, 0, 2, 3, 2, 1, 0, 2, 1, 2, 4, 3, 4], []),
   ([0, 0, 2, 2, 1, 0, 4, 3, 2, 1, 2, 4, 3], [24962460566528, 24986254241268]),
   ([0, 0, 2, 2, 1, 0, 3, 2, 1, 2, 4, 3, 4], [33653597107648, 33655760022578]),
   ([0, 0, 2, 2, 1, 0, 2, 1, 4, 3, 2, 4, 3], [27851736602757]),
   ([0, 0, 2, 2, 1, 0, 2, 1, 3, 2, 4, 3, 4], [30777735328407]),
   ([0, 0, 1, 0, 4, 3, 2, 4, 3, 2, 2, 1, 2], [16976767735797])]

def replayTables32422_1 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 2, 4, 3, 2, 2, 1, 2, 4], [([p 0,p 0,m 1,m 0,m 3,m 2,p 4,m 3,p 2,p 2,m 1,p 2,p 4], replay6)]),
   ([0, 0, 1, 0, 4, 3, 2, 2, 4, 3, 2, 1, 2], [([p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 2,m 4,p 3,p 2,m 1,p 2], replay5),
     ([p 0,p 0,m 1,p 0,m 4,p 3,m 2,m 2,m 4,p 3,m 2,p 1,m 2], replay7)]),
   ([0, 0, 1, 0, 3, 2, 2, 4, 3, 2, 1, 2, 4], [([p 0,p 0,m 1,m 0,p 3,m 2,m 2,m 4,p 3,p 2,m 1,p 2,m 4], replay6),
     ([p 0,p 0,m 1,p 0,p 3,m 2,m 2,m 4,p 3,m 2,p 1,m 2,m 4], replay8)]),
   ([0, 0, 1, 0, 2, 4, 3, 2, 4, 3, 2, 1, 2], [([p 0,p 0,m 1,p 0,m 2,m 4,p 3,m 2,m 4,p 3,p 2,m 1,p 2], replay9),
     ([p 0,p 0,m 1,m 0,p 2,p 4,m 3,m 2,p 4,m 3,p 2,m 1,p 2], replay5),
     ([p 0,p 0,p 1,m 0,m 2,p 4,m 3,m 2,p 4,m 3,p 2,m 1,p 2], replay10),
     ([p 0,p 0,m 1,m 0,p 2,p 4,m 3,p 2,p 4,m 3,m 2,p 1,m 2], replay5),
     ([p 0,p 0,m 1,p 0,p 2,p 4,m 3,m 2,p 4,m 3,m 2,p 1,m 2], replay11)]),
   ([0, 0, 1, 0, 2, 3, 2, 4, 3, 2, 1, 2, 4], [([p 0,p 0,m 1,m 0,p 2,m 3,m 2,p 4,m 3,p 2,m 1,p 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,m 2,m 3,m 2,p 4,m 3,p 2,m 1,p 2,p 4], replay12),
     ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,p 4,m 3,m 2,p 1,m 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,p 2,m 3,m 2,p 4,m 3,m 2,p 1,m 2,p 4], replay13),
     ([p 0,p 0,m 1,p 0,m 2,p 3,m 2,m 4,p 3,p 2,m 1,p 2,m 4], replay14)]),
   ([0, 0, 1, 0, 4, 3, 2, 2, 2, 1, 4, 3, 2], [])]

def replayCodes32422_1 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 2, 4, 3, 2, 2, 1, 2, 4], [29789197902817]),
   ([0, 0, 1, 0, 4, 3, 2, 2, 4, 3, 2, 1, 2], [16981853741018, 19860907870398]),
   ([0, 0, 1, 0, 3, 2, 2, 4, 3, 2, 1, 2, 4], [32928088642318, 33189820834688]),
   ([0, 0, 1, 0, 2, 4, 3, 2, 4, 3, 2, 1, 2], [16981855935837, 16984001121847, 16984001136367, 19863035765387, 19863055251227]),
   ([0, 0, 1, 0, 2, 3, 2, 4, 3, 2, 1, 2, 4], [29789855430127, 29789855444647, 30051585852267, 30051587622497, 32928088787397]),
   ([0, 0, 1, 0, 4, 3, 2, 2, 2, 1, 4, 3, 2], [])]

def replayTables32422_2 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 2, 2, 2, 1, 4, 3, 2, 4], []),
   ([0, 0, 1, 0, 2, 4, 3, 2, 2, 1, 4, 3, 2], [([p 0,p 0,m 1,m 0,m 2,m 4,p 3,m 2,m 2,p 1,m 4,p 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,m 4,p 3,m 2,m 2,m 1,m 4,p 3,p 2], replay5),
     ([p 0,p 0,p 1,m 0,m 2,m 4,p 3,m 2,m 2,m 1,m 4,p 3,p 2], replay15),
     ([p 0,p 0,m 1,m 0,m 2,p 4,m 3,p 2,p 2,m 1,p 4,m 3,p 2], replay5),
     ([p 0,p 0,m 1,p 0,m 2,m 4,p 3,m 2,m 2,p 1,m 4,p 3,m 2], replay15),
     ([p 0,p 0,m 1,m 0,p 2,m 4,p 3,m 2,m 2,m 1,m 4,p 3,m 2], replay5),
     ([p 0,p 0,p 1,p 0,m 2,m 4,p 3,m 2,m 2,m 1,m 4,p 3,m 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,p 4,m 3,p 2,p 2,m 1,p 4,m 3,m 2], replay5)]),
   ([0, 0, 1, 0, 2, 3, 2, 2, 1, 4, 3, 2, 4], [([p 0,p 0,m 1,m 0,m 2,m 3,p 2,p 2,m 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 3,p 2,p 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,m 2,p 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,p 3,m 2,m 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,m 2,m 1,m 4,p 3,p 2,m 4], replay16),
     ([p 0,p 0,m 1,p 0,m 2,p 3,m 2,m 2,p 1,m 4,p 3,m 2,m 4], replay16),
     ([p 0,p 0,m 1,m 0,p 2,p 3,m 2,m 2,m 1,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,p 0,m 2,p 3,m 2,m 2,m 1,m 4,p 3,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 2, 2, 4, 3, 2, 1, 4, 3, 2], [([p 0,p 0,m 1,p 0,m 2,m 2,m 4,p 3,p 2,p 1,m 4,p 3,p 2], replay17),
     ([p 0,p 0,p 1,p 0,m 2,m 2,m 4,p 3,p 2,m 1,m 4,p 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,m 2,m 4,p 3,p 2,m 1,m 4,p 3,p 2], replay5),
     ([p 0,p 0,p 1,m 0,m 2,m 2,p 4,m 3,p 2,p 1,p 4,m 3,p 2], replay18),
     ([p 0,p 0,p 1,p 0,m 2,m 2,p 4,m 3,m 2,p 1,p 4,m 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,p 2,p 4,m 3,m 2,m 1,p 4,m 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,m 2,m 4,p 3,p 2,m 1,m 4,p 3,m 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,p 2,p 4,m 3,m 2,m 1,p 4,m 3,m 2], replay5)]),
   ([0, 0, 1, 0, 2, 2, 3, 2, 1, 4, 3, 2, 4], [([p 0,p 0,p 1,m 0,m 2,m 2,m 3,p 2,p 1,p 4,m 3,p 2,p 4], replay19),
     ([p 0,p 0,p 1,p 0,m 2,m 2,m 3,m 2,p 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,p 2,m 3,m 2,m 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,p 2,m 3,m 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,m 2,m 2,p 3,p 2,p 1,m 4,p 3,p 2,m 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 2,p 3,p 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 2,p 3,p 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 2,p 3,p 2,m 1,m 4,p 3,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 2, 4, 3, 2, 2, 1, 2, 4, 3], [([p 0,p 0,m 1,m 0,m 2,p 4,m 3,p 2,p 2,m 1,p 2,p 4,m 3], replay21)])]

def replayCodes32422_2 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 2, 2, 2, 1, 4, 3, 2, 4], []),
   ([0, 0, 1, 0, 2, 4, 3, 2, 2, 1, 4, 3, 2], [17957188845718, 17959546778768, 17959546793288, 18218688803877, 21095617221108, 21097975155489, 21097975168678, 21357117180598]),
   ([0, 0, 1, 0, 2, 3, 2, 2, 1, 4, 3, 2, 4], [29902099778167, 30187411448778, 33016755416778, 33016969761018, 33016969775538, 33302067086058, 33302281431629, 33302281444818]),
   ([0, 0, 1, 0, 2, 2, 4, 3, 2, 1, 4, 3, 2], [17956998643156, 17959356590726, 17959356592178, 18216390605986, 18216604963536, 18218962736987, 21097784968899, 21357391113708]),
   ([0, 0, 1, 0, 2, 2, 3, 2, 1, 4, 3, 2, 4], [29901890411746, 29901909897586, 29902124082227, 30187435752838, 33016737538786, 33016951897546, 33016951898998, 33302263569609]),
   ([0, 0, 1, 0, 2, 4, 3, 2, 2, 1, 2, 4, 3], [27815535906247])]

def replayTables32422_3 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 3, 2, 2, 1, 2, 4, 3, 4], [([p 0,p 0,m 1,m 0,m 2,m 3,p 2,p 2,m 1,p 2,p 4,m 3,p 4], replay22)]),
   ([0, 0, 1, 0, 2, 2, 4, 3, 2, 1, 2, 4, 3], [([p 0,p 0,m 1,m 0,m 2,m 2,m 4,p 3,p 2,m 1,p 2,m 4,p 3], replay21),
     ([p 0,p 0,m 1,p 0,m 2,m 2,m 4,p 3,m 2,p 1,m 2,m 4,p 3], replay23)]),
   ([0, 0, 1, 0, 2, 2, 3, 2, 1, 2, 4, 3, 4], [([p 0,p 0,m 1,m 0,m 2,m 2,p 3,p 2,m 1,p 2,m 4,p 3,m 4], replay22),
     ([p 0,p 0,m 1,p 0,m 2,m 2,p 3,m 2,p 1,m 2,m 4,p 3,m 4], replay24)]),
   ([0, 0, 1, 0, 2, 2, 2, 1, 4, 3, 2, 4, 3], []),
   ([0, 0, 1, 0, 2, 2, 2, 1, 3, 2, 4, 3, 4], []),
   ([0, 0, 2, 1, 0, 4, 3, 2, 1, 4, 3, 2, 2], [([p 0,p 0,m 2,m 1,p 0,m 4,p 3,m 2,m 1,m 4,p 3,p 2,p 2], replay25),
     ([p 0,p 0,m 2,m 1,m 0,p 4,m 3,m 2,p 1,p 4,m 3,p 2,p 2], replay25),
     ([p 0,p 0,m 2,p 1,m 0,p 4,m 3,m 2,m 1,p 4,m 3,p 2,p 2], replay25),
     ([p 0,p 0,p 2,m 1,p 0,m 4,p 3,p 2,m 1,m 4,p 3,m 2,m 2], replay25),
     ([p 0,p 0,p 2,m 1,m 0,p 4,m 3,p 2,p 1,p 4,m 3,m 2,m 2], replay25),
     ([p 0,p 0,p 2,m 1,p 0,p 4,m 3,m 2,p 1,p 4,m 3,m 2,m 2], replay25),
     ([p 0,p 0,p 2,p 1,m 0,p 4,m 3,p 2,m 1,p 4,m 3,m 2,m 2], replay25),
     ([p 0,p 0,p 2,p 1,p 0,p 4,m 3,m 2,m 1,p 4,m 3,m 2,m 2], replay25)])]

def replayCodes32422_3 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 3, 2, 2, 1, 2, 4, 3, 4], [30774540423837]),
   ([0, 0, 1, 0, 2, 2, 4, 3, 2, 1, 2, 4, 3], [24962461234448, 24986255068908]),
   ([0, 0, 1, 0, 2, 2, 3, 2, 1, 2, 4, 3, 4], [33653597775568, 33655760850218]),
   ([0, 0, 1, 0, 2, 2, 2, 1, 4, 3, 2, 4, 3], []),
   ([0, 0, 1, 0, 2, 2, 2, 1, 3, 2, 4, 3, 4], []),
   ([0, 0, 2, 1, 0, 4, 3, 2, 1, 4, 3, 2, 2], [17324830076467, 17348196819647, 17348411177197, 20748550636507, 20771917379687, 20771936852217, 20772131737237, 20772151209767])]

def replayTables32422_4 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 2, 1, 0, 3, 2, 1, 4, 3, 2, 2, 4], [([p 0,p 0,m 2,m 1,m 0,m 3,m 2,p 1,p 4,m 3,p 2,p 2,p 4], replay26),
     ([p 0,p 0,m 2,p 1,m 0,m 3,m 2,m 1,p 4,m 3,p 2,p 2,p 4], replay26),
     ([p 0,p 0,p 2,m 1,m 0,m 3,p 2,p 1,p 4,m 3,m 2,m 2,p 4], replay26),
     ([p 0,p 0,p 2,m 1,p 0,m 3,m 2,p 1,p 4,m 3,m 2,m 2,p 4], replay26),
     ([p 0,p 0,p 2,p 1,m 0,m 3,p 2,m 1,p 4,m 3,m 2,m 2,p 4], replay26),
     ([p 0,p 0,p 2,p 1,p 0,m 3,m 2,m 1,p 4,m 3,m 2,m 2,p 4], replay26),
     ([p 0,p 0,m 2,m 1,p 0,p 3,m 2,m 1,m 4,p 3,p 2,p 2,m 4], replay26),
     ([p 0,p 0,p 2,m 1,p 0,p 3,p 2,m 1,m 4,p 3,m 2,m 2,m 4], replay26)]),
   ([0, 0, 2, 1, 0, 4, 3, 2, 1, 2, 4, 3, 2], [([p 0,p 0,m 2,m 1,m 0,m 4,p 3,p 2,m 1,p 2,m 4,p 3,m 2], replay27),
     ([p 0,p 0,m 2,m 1,p 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,m 2], replay28)]),
   ([0, 0, 2, 1, 0, 3, 2, 1, 2, 4, 3, 2, 4], [([p 0,p 0,m 2,m 1,m 0,p 3,p 2,m 1,p 2,m 4,p 3,m 2,m 4], replay27),
     ([p 0,p 0,m 2,m 1,p 0,p 3,m 2,p 1,m 2,m 4,p 3,m 2,m 4], replay29)]),
   ([0, 0, 2, 1, 0, 2, 1, 4, 3, 2, 4, 3, 2], [([p 0,p 0,m 2,p 1,m 0,m 2,m 1,p 4,m 3,p 2,p 4,m 3,p 2], replay25),
     ([p 0,p 0,p 2,m 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3,p 2], replay27),
     ([p 0,p 0,m 2,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,p 2], replay25),
     ([p 0,p 0,p 2,m 1,p 0,p 2,m 1,m 4,p 3,m 2,m 4,p 3,m 2], replay25),
     ([p 0,p 0,p 2,m 1,m 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 2], replay25)]),
   ([0, 0, 2, 1, 0, 2, 1, 3, 2, 4, 3, 2, 4], [([p 0,p 0,m 2,p 1,m 0,m 2,m 1,m 3,p 2,p 4,m 3,p 2,p 4], replay26),
     ([p 0,p 0,p 2,m 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,p 2,p 4], replay27),
     ([p 0,p 0,m 2,p 1,p 0,m 2,m 1,m 3,m 2,p 4,m 3,p 2,p 4], replay26),
     ([p 0,p 0,p 2,m 1,m 0,p 2,p 1,m 3,m 2,p 4,m 3,m 2,p 4], replay26),
     ([p 0,p 0,p 2,m 1,p 0,p 2,m 1,p 3,m 2,m 4,p 3,m 2,m 4], replay26)]),
   ([0, 0, 2, 1, 0, 4, 3, 2, 1, 2, 2, 4, 3], [([p 0,p 0,m 2,m 1,m 0,p 4,m 3,p 2,m 1,p 2,p 2,p 4,m 3], replay27)])]

def replayCodes32422_4 : List (List Nat × List Nat) :=
  [([0, 0, 2, 1, 0, 3, 2, 1, 4, 3, 2, 2, 4], [29822964092637, 29822983578477, 30134211416167, 30134213173087, 30134230902007, 30134232658927, 32959268192027, 33270515515557]),
   ([0, 0, 2, 1, 0, 4, 3, 2, 1, 2, 4, 3, 2], [21099884857228, 21102047918568]),
   ([0, 0, 2, 1, 0, 3, 2, 1, 2, 4, 3, 2, 4], [33302455003588, 33302651632218]),
   ([0, 0, 2, 1, 0, 2, 1, 4, 3, 2, 4, 3, 2], [18221760150507, 18224117938357, 18224118083557, 21102977182717, 21362544543517]),
   ([0, 0, 2, 1, 0, 2, 1, 3, 2, 4, 3, 2, 4], [29902370447907, 29902584646947, 29902584792147, 30187894545997, 33302725715557]),
   ([0, 0, 2, 1, 0, 4, 3, 2, 1, 2, 2, 4, 3], [27817679439397])]

def replayTables32422_5 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 2, 1, 0, 3, 2, 1, 2, 2, 4, 3, 4], [([p 0,p 0,m 2,m 1,m 0,m 3,p 2,m 1,p 2,p 2,p 4,m 3,p 4], replay27)]),
   ([0, 0, 2, 1, 0, 2, 1, 4, 3, 2, 2, 4, 3], [([p 0,p 0,p 2,m 1,m 0,p 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3], replay27),
     ([p 0,p 0,m 2,p 1,p 0,m 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3], replay27)]),
   ([0, 0, 2, 1, 0, 2, 1, 3, 2, 2, 4, 3, 4], [([p 0,p 0,p 2,m 1,m 0,p 2,m 1,p 3,m 2,m 2,m 4,p 3,m 4], replay27),
     ([p 0,p 0,m 2,p 1,p 0,m 2,m 1,p 3,m 2,m 2,m 4,p 3,m 4], replay27)]),
   ([0, 0, 2, 1, 0, 2, 1, 2, 4, 3, 2, 4, 3], [([p 0,p 0,p 2,m 1,m 0,p 2,m 1,p 2,p 4,m 3,m 2,p 4,m 3], replay27)]),
   ([0, 0, 2, 1, 0, 2, 1, 2, 3, 2, 4, 3, 4], [([p 0,p 0,p 2,m 1,m 0,p 2,m 1,p 2,m 3,m 2,p 4,m 3,p 4], replay27)]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 2, 2, 2], [])]

def replayCodes32422_5 : List (List Nat × List Nat) :=
  [([0, 0, 2, 1, 0, 3, 2, 1, 2, 2, 4, 3, 4], [30774735239887]),
   ([0, 0, 2, 1, 0, 2, 1, 4, 3, 2, 2, 4, 3], [24993590887508, 24993591032708]),
   ([0, 0, 2, 1, 0, 2, 1, 3, 2, 2, 4, 3, 4], [33656417883848, 33656418029048]),
   ([0, 0, 2, 1, 0, 2, 1, 2, 4, 3, 2, 4, 3], [27851754770907]),
   ([0, 0, 2, 1, 0, 2, 1, 2, 3, 2, 4, 3, 4], [30777753496557]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 2, 2, 2], [])]

def replayTables32422_6 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 2, 2, 4], []),
   ([0, 0, 1, 0, 4, 3, 2, 1, 2, 4, 3, 2, 2], [([p 0,p 0,m 1,m 0,m 4,p 3,p 2,m 1,p 2,m 4,p 3,m 2,m 2], replay5),
     ([p 0,p 0,m 1,p 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,m 2,m 2], replay30)]),
   ([0, 0, 1, 0, 3, 2, 1, 2, 4, 3, 2, 2, 4], [([p 0,p 0,m 1,m 0,p 3,p 2,m 1,p 2,m 4,p 3,m 2,m 2,m 4], replay6),
     ([p 0,p 0,m 1,p 0,p 3,m 2,p 1,m 2,m 4,p 3,m 2,m 2,m 4], replay31)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 2, 2], [([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3,p 2,p 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,p 2,p 2], replay5),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 4,p 3,p 2,m 4,p 3,m 2,m 2], replay32),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 4,p 3,p 2,m 4,p 3,m 2,m 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,p 2,m 4,p 3,m 2,m 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,p 3,m 2,m 2], replay5),
     ([p 0,p 0,p 1,m 0,p 2,p 1,p 4,m 3,p 2,p 4,m 3,m 2,m 2], replay33),
     ([p 0,p 0,p 1,p 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 2,m 2], replay5)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 2, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,p 2,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 4,m 3,p 2,p 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,p 2,p 4,m 3,m 2,m 2,p 4], replay33),
     ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,m 2,p 4,m 3,m 2,m 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,p 2,p 1,p 3,p 2,m 4,p 3,m 2,m 2,m 4], replay32),
     ([p 0,p 0,p 1,p 0,p 2,m 1,p 3,p 2,m 4,p 3,m 2,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 2,m 4,p 3,m 2,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,m 4,p 3,m 2,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 2, 2, 4, 3, 2], [([p 0,p 0,m 1,m 0,p 4,m 3,p 2,m 1,p 2,p 2,p 4,m 3,m 2], replay5)])]

def replayCodes32422_6 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 2, 2, 4], []),
   ([0, 0, 1, 0, 4, 3, 2, 1, 2, 4, 3, 2, 2], [20748741610928, 20748938252868]),
   ([0, 0, 1, 0, 3, 2, 1, 2, 4, 3, 2, 2, 4], [33270532994128, 33270550869458]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 2, 2], [17348879877957, 17348879892598, 20748808211506, 20748808372436, 20748808373888, 20748808388529, 20772405405236, 20772619762786]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 2, 4], [29823025494087, 29823025508728, 30134254940956, 30134274426796, 33270537956096, 33270538117026, 33270538118478, 33270538133119]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 2, 2, 4, 3, 2], [21359450209307])]

def replayTables32422_7 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 2, 1, 2, 2, 4, 3, 2, 4], [([p 0,p 0,m 1,m 0,m 3,p 2,m 1,p 2,p 2,p 4,m 3,m 2,p 4], replay6)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 2, 4, 3, 2], [([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 4,p 3,m 2,m 2,m 4,p 3,m 2], replay5),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 4,p 3,m 2,m 2,m 4,p 3,m 2], replay32),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3,m 2], replay33),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3,m 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,p 2,p 2,p 4,m 3,m 2], replay5),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,p 2,p 2,p 4,m 3,m 2], replay5)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 2, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,p 2,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,p 2,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,m 2,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,m 2,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,m 2,m 2,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,m 2,m 2,m 4,p 3,m 2,m 4], replay32),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 2,m 2,m 4,p 3,m 2,m 4], replay33),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,m 2,m 2,m 4,p 3,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 2, 1, 2, 4, 3, 2, 4, 3, 2], [([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 4,m 3,p 2,p 4,m 3,p 2], replay5),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,p 4,m 3,m 2,p 4,m 3,p 2], replay5),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 2,p 4,m 3,m 2,p 4,m 3,p 2], replay32),
     ([p 0,p 0,m 1,p 0,p 2,m 1,p 2,m 4,p 3,m 2,m 4,p 3,m 2], replay34),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 2,p 4,m 3,m 2,p 4,m 3,m 2], replay33)]),
   ([0, 0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 2, 4], [([p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 3,p 2,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 3,m 2,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 2,m 3,m 2,p 4,m 3,p 2,p 4], replay32),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 2,m 3,m 2,p 4,m 3,m 2,p 4], replay33),
     ([p 0,p 0,m 1,p 0,p 2,m 1,p 2,p 3,m 2,m 4,p 3,m 2,m 4], replay35)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 2, 2, 4, 3], [])]

def replayCodes32422_7 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 2, 1, 2, 2, 4, 3, 2, 4], [30187623582227]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 2, 4, 3, 2], [17964286509698, 17964286524339, 21102714725368, 21102714738678, 21102714886298, 21102714899608, 21359534541467, 21359534556108]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 2, 4], [30187630463497, 30187630478138, 33017399767188, 33017399781829, 33302711276748, 33302711290058, 33302711437678, 33302711450988]),
   ([0, 0, 1, 0, 2, 1, 2, 4, 3, 2, 4, 3, 2], [18221763267467, 18224119590007, 18224121213827, 21102978847677, 21362547966607]),
   ([0, 0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 2, 4], [29902373564867, 29902586298597, 29902587922417, 30187897969087, 33302727380517]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 2, 2, 4, 3], [])]

def replayTables32422_8 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 3, 2, 2, 2, 4, 3, 4], []),
   ([0, 0, 1, 0, 2, 1, 2, 4, 3, 2, 2, 4, 3], [([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 4,p 3,m 2,m 2,m 4,p 3], replay21),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 2,m 4,p 3,m 2,m 2,m 4,p 3], replay32)]),
   ([0, 0, 1, 0, 2, 1, 2, 3, 2, 2, 4, 3, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,p 2,p 3,m 2,m 2,m 4,p 3,m 4], replay22),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 2,p 3,m 2,m 2,m 4,p 3,m 4], replay32)]),
   ([0, 0, 1, 0, 2, 1, 2, 2, 4, 3, 2, 4, 3], [([p 0,p 0,m 1,m 0,p 2,m 1,p 2,p 2,p 4,m 3,m 2,p 4,m 3], replay21)]),
   ([0, 0, 1, 0, 2, 1, 2, 2, 3, 2, 4, 3, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,p 2,p 2,m 3,m 2,p 4,m 3,p 4], replay22)])]

def replayCodes32422_8 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 3, 2, 2, 2, 4, 3, 4], []),
   ([0, 0, 1, 0, 2, 1, 2, 4, 3, 2, 2, 4, 3], [24993592539158, 24993594162978]),
   ([0, 0, 1, 0, 2, 1, 2, 3, 2, 2, 4, 3, 4], [33656419535498, 33656421159318]),
   ([0, 0, 1, 0, 2, 1, 2, 2, 4, 3, 2, 4, 3], [27851756422557]),
   ([0, 0, 1, 0, 2, 1, 2, 2, 3, 2, 4, 3, 4], [30777755148207])]

end Jones.ThirteenCrossing.HintedProfiles
