import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path22432_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 3, .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 9, .braid 0 0 2],
   .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]

private def path22432_1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 9, .braid 0 0 2], .flype 12 2 3 false,
   .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]

private def path22432_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 2, .braid 0 2 2, .cycle 5, .braid 0 0 0, .cycle 2,
   .braid 0 0 2, .cycle 2, .cancel 0 3]]

private def path22432_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 1 1 1, .cycle 5, .exposeCycle 6, .cycle 10, .exposeCycle 3,
   .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 2, .braid 0 1 2, .cycle 7, .braid 0 0 2, .cycle
   2, .cancel 0 3]]

private def path22432_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10, .braid 0 0 0, .cycle 7, .braid 0 0 4], .exchange 1 8 false, .fixed 5
   [.braid 0 0 0, .cycle 8, .cancel 0 4]]

private def path22432_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 7, .braid 0 0 1, .cycle 2, .braid 0 0 0, .exposeCycle
   4, .exposeCycle 4, .cycle 2, .braid 2 2 2, .cycle 4, .braid 0 2 5, .cycle 11, .braid 1 1 1],
   .trim 1 true]

private def path22432_6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .exposeCycle 7, .cycle 12, .exposeCycle 2, .braid 1 1 1, .cycle 5, .braid 0
   1 2, .cycle 2, .braid 0 1 1, .cycle 8, .braid 1 2 3], .exchange 1 7 true, .fixed 5 [.braid 0 0
   0, .cycle 7, .cancel 0 5]]

private def path22432_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 6, .braid 0 1 2, .cycle 2, .braid 0 1 1, .exposeCycle
   3, .exposeCycle 4, .cycle 2, .braid 2 2 2, .cycle 4, .braid 0 2 5, .cycle 11, .braid 1 1 1],
   .trim 1 true]

private def path22432_8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5,.cycle 2,.insert 2 .negative,.cycle 13,.braid 0 0 0, .cycle 3,.exposeCycle
   1,.cycle 14, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 2,.insert 4 .negative,.cycle 15,.braid 0 0 0, .cycle 14,.cycle 2,.cancel 0 0,.cycle 13,
   .cycle 14,.cycle 2,.insert 4 .negative,.cycle 15,.braid 0 0 0, .cycle 14,.cycle 2,.cancel 0
   0,.cycle 13,.cycle 2,.insert 3 .negative,.cycle 15,.braid 0 0 0, .cycle 17,.insert 4
   .negative,.cycle 2,.cycle 18,.insert 3 .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle
   4,.cycle 20,.insert 1 .negative,.cycle 5,.cycle 21,.insert 0 .negative,.cycle 6,.cycle 22,.cycle
   21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle
   23,.braid 0 0 0,.cycle 4,.cycle 25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle 20,.exposeCycle
   1,.cycle 26,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 6,.cycle 23,.exposeCycle 1,.cycle 26,.cycle
   4,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
   20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle
   22,.braid 0 0 0,.cycle 5,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.exposeCycle
   1,.cycle 26,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle 1,.cycle 26,.cycle
   5,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 26,.cycle
   9,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 7,.cycle
   16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 19,.exposeCycle
   1,.cycle 26,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 15,.cancel 0 0,.cycle
   10,.cycle 14,.cancel 0 0,.cycle 9,.cycle 17,.insert 3 .negative,.cycle 8,.cycle 18,.insert 2
   .negative,.cycle 9,.cycle 19,.insert 1 .negative,.cycle 10,.cycle 20,.insert 0 .negative,.cycle
   11,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 30,.cycle
   14,.cycle 18,.braid 0 0 0,.cycle 13,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   16,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 14,.braid 0 0
   0,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.exposeCycle 1,.cycle
   30,.cycle 14,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.braid 0 0 0,.cycle
   18,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle
   15,.cycle 11,.cancel 0 0,.cycle 18,.cycle 10,.cancel 0 0,.cycle 17,.cycle 13,.insert 3
   .negative,.cycle 16,.cycle 14,.insert 2 .negative,.cycle 17,.cycle 15,.insert 1 .negative,.cycle
   18,.cycle 16,.insert 0 .negative,.cycle 19,.cycle 12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle
   13,.exposeCycle 1,.cycle 34,.cycle 22,.cycle 14,.braid 0 0 0,.cycle 21,.cycle 11,.exposeCycle
   1,.cycle 34,.cycle 24,.cycle 12,.braid 0 0 0,.cycle 23,.cycle 14,.exposeCycle 1,.cycle 34,.cycle
   21,.cycle 10,.braid 0 0 0,.cycle 25,.cycle 12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle
   13,.exposeCycle 1,.cycle 34,.cycle 22,.cycle 8,.braid 0 0 0,.cycle 27,.cycle 7,.exposeCycle
   1,.cycle 34,.cycle 28,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle 8,.braid 0 0 0,.cycle
   27,.cycle 11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle 10,.exposeCycle 1,.cycle 34,.cycle
   25,.cycle 12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 34,.cycle
   24,.cycle 6,.braid 0 0 0,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 34,.cycle 27,.cycle
   9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle
   5,.exposeCycle 1,.cycle 34,.cycle 30,.cycle 6,.braid 0 0 0,.cycle 29,.cycle 8,.exposeCycle
   1,.cycle 34,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle 4,.cancel 0 0,.cycle
   29,.cycle 3,.cancel 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle 27,.cycle 1,.cancel 0 0,.cycle
   26,.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle 2], .trim 24 false, .fixed 4 [.cycle 1,.cycle
   22,.cancel 0 0,.cycle 22,.insert 0 .positive,.cycle 2,.cycle 23,.insert 1 .positive,.cycle
   3,.cycle 24,.insert 2 .positive,.cycle 4,.cycle 25,.insert 3 .positive,.cycle 5,.cycle 26,.cycle
   25,.exposeCycle 1,.cycle 29,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 29,.cycle 4,.cycle
   27,.braid 0 0 0,.cycle 3,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0
   0,.cycle 5,.cycle 27,.exposeCycle 1,.cycle 29,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 29,.cycle
   7,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle 22,.braid 0
   0 0,.cycle 8,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.exposeCycle 1,.cycle
   29,.cycle 5,.cycle 21,.exposeCycle 1,.cycle 29,.cycle 9,.cycle 22,.braid 0 0 0,.cycle 8,.cycle
   24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 20,.braid 0 0 0,.cycle 10,.cycle 22,.exposeCycle
   1,.cycle 29,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle 19,.exposeCycle 1,.cycle
   29,.cycle 11,.cycle 20,.exposeCycle 1,.cycle 29,.cycle 10,.cycle 21,.braid 0 0 0,.cycle 9,.cycle
   14,.braid 0 0 0,.cycle 16,.cycle 13,.exposeCycle 1,.cycle 29,.cycle 17,.cycle 12,.exposeCycle
   1,.cycle 29,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle 14,.braid 0 0 0,.cycle
   16,.cycle 13,.exposeCycle 1,.cycle 29,.cycle 17,.cycle 17,.exposeCycle 1,.cycle 29,.cycle
   13,.cycle 16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle 14,.braid 0 0 0,.cycle 16,.cycle
   18,.cancel 0 0,.cycle 10,.cycle 17,.cancel 0 0,.cycle 9,.cycle 16,.cancel 0 0,.cycle 8,.cycle
   11,.exposeCycle 1,.cycle 23,.cycle 13,.cycle 12,.exposeCycle 1,.cycle 23,.cycle 12,.cycle
   13,.braid 0 0 0,.cycle 11,.cycle 6,.braid 0 0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle
   23,.cycle 19,.cycle 4,.exposeCycle 1,.cycle 23,.cycle 20,.cycle 8,.exposeCycle 1,.cycle
   23,.cycle 16,.cycle 6,.braid 0 0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle
   9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 6,.braid
   0 0 0,.cycle 18,.cycle 10,.cancel 0 0,.cycle 12,.cycle 9,.cancel 0 0,.cycle 11,.cycle 8,.cancel
   0 0,.cycle 10,.cycle 3,.cancel 0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0
   0,.cycle 11,.cancel 0 0]]

private def path22432_9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.cycle 2,.insert 3 .positive,.cycle 13,.braid 0 0 0, .cycle 6,.cycle
   2,.insert 4 .positive,.cycle 15,.braid 0 0 0, .cycle 17,.insert 4 .positive,.cycle 2,.cycle
   18,.insert 3 .positive,.cycle 3,.cycle 19,.insert 2 .positive,.cycle 4,.cycle 20,.insert 1
   .positive,.cycle 5,.cycle 21,.insert 0 .positive,.cycle 6,.cycle 22,.cycle 21,.exposeCycle
   1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle
   3,.cycle 25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle 20,.braid 0 0 0,.cycle 7,.cycle
   22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle
   24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle 19,.braid 0 0 0,.cycle 8,.cycle 21,.exposeCycle
   1,.cycle 26,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 23,.exposeCycle 1,.cycle
   26,.cycle 4,.cycle 18,.cancel 0 0,.cycle 7,.cycle 22,.insert 3 .positive,.cycle 5,.cycle
   23,.insert 2 .positive,.cycle 6,.cycle 24,.insert 1 .positive,.cycle 7,.cycle 21,.exposeCycle
   1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 20,.exposeCycle
   1,.cycle 30,.cycle 11,.cycle 18,.braid 0 0 0,.cycle 13,.cycle 20,.braid 0 0 0,.cycle 11,.cycle
   22,.braid 0 0 0,.cycle 9,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 19,.exposeCycle
   1,.cycle 30,.cycle 12,.cycle 20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 15,.exposeCycle
   1,.cycle 30,.cycle 16,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle
   13,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 14,.exposeCycle 1,.cycle 30,.cycle
   17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.braid 0 0 0,.cycle 15,.cycle
   18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle
   14,.braid 0 0 0,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.exposeCycle
   1,.cycle 30,.cycle 14,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.exposeCycle
   1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.braid 0 0 0,.cycle
   16,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.braid 0 0 0,.cycle 18,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle
   12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.braid 0 0 0,.cycle 18,.cycle 9,.exposeCycle
   1,.cycle 30,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 8,.cancel 0 0,.cycle 21,.cycle 12,.insert
   3 .positive,.cycle 19,.cycle 13,.insert 2 .positive,.cycle 20,.cycle 14,.insert 1
   .positive,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle 12,.exposeCycle 1,.cycle
   34,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle 8,.braid 0 0 0,.cycle 27,.cycle
   10,.braid 0 0 0,.cycle 25,.cycle 12,.braid 0 0 0,.cycle 23,.cycle 11,.exposeCycle 1,.cycle
   34,.cycle 24,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle 10,.exposeCycle 1,.cycle
   34,.cycle 25,.cycle 5,.braid 0 0 0,.cycle 30,.cycle 7,.exposeCycle 1,.cycle 34,.cycle 28,.cycle
   8,.exposeCycle 1,.cycle 34,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle
   4,.cancel 0 0,.cycle 29,.cycle 3,.cancel 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle 27,.cycle
   1,.cancel 0 0,.cycle 26,.cancel 0 0, .cycle 22], .flype 0 2 3 false, .fixed 5 [.cycle 25, .cycle
   25,.insert 0 .negative,.cycle 2,.cycle 26,.insert 1 .negative,.cycle 3,.cycle 27,.insert 2
   .negative,.cycle 4,.cycle 28,.insert 3 .negative,.cycle 5,.cycle 29,.insert 4 .negative,.cycle
   6,.cycle 30,.cycle 25,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle
   23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle
   25,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle 28,.exposeCycle
   1,.cycle 34,.cycle 7,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle 25,.braid 0 0 0,.cycle
   10,.cycle 29,.cancel 0 0,.cycle 4,.cycle 28,.cancel 0 0,.cycle 3,.cycle 27,.cancel 0 0,.cycle
   2,.cycle 26,.cancel 0 0,.cycle 1,.cycle 26,.insert 3 .negative,.cycle 3,.cycle 27,.insert 4
   .negative,.cycle 4,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 23,.exposeCycle 1,.cycle
   30,.cycle 8,.cycle 24,.braid 0 0 0,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 9,.cycle 24,.exposeCycle
   1,.cycle 30,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 20,.exposeCycle 1,.cycle
   30,.cycle 11,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 9,.cycle
   24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 19,.braid 0 0 0,.cycle 12,.cycle 21,.exposeCycle
   1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 23,.exposeCycle
   1,.cycle 30,.cycle 8,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 19,.braid 0 0 0,.cycle
   12,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle
   9,.cycle 17,.braid 0 0 0,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle
   20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle
   16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle
   18,.braid 0 0 0,.cycle 13,.cycle 20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 11,.braid 0 0
   0,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 9,.exposeCycle 1,.cycle
   30,.cycle 22,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 11,.braid 0 0 0,.cycle
   20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 14,.exposeCycle 1,.cycle 30,.cycle
   17,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 11,.braid 0 0 0,.cycle 20,.cycle
   15,.cancel 0 0,.cycle 14,.cycle 14,.cancel 0 0,.cycle 13,.cycle 13,.cancel 0 0,.cycle 12,.cycle
   12,.cancel 0 0,.cycle 11,.cycle 12,.insert 3 .negative,.cycle 13,.cycle 13,.insert 4
   .negative,.cycle 14,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19,.cycle 9,.exposeCycle 1,.cycle
   26,.cycle 18,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 11,.braid 0 0 0,.cycle
   16,.cycle 7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 26,.cycle
   19,.cycle 9,.exposeCycle 1,.cycle 26,.cycle 18,.cycle 10,.braid 0 0 0,.cycle 17,.cycle
   6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 8,.braid
   0 0 0,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 5,.exposeCycle 1,.cycle
   26,.cycle 22,.cycle 6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 7,.exposeCycle 1,.cycle
   26,.cycle 20,.cycle 8,.braid 0 0 0,.cycle 19,.cycle 4,.cancel 0 0,.cycle 21,.cycle 3,.cancel 0
   0,.cycle 20,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0, .cycle
   2,.insert 3 .negative,.cycle 17, .cycle 3,.cancel 0 0, .cycle 14,.braid 0 0 0, .cycle 17,.insert
   4 .positive,.cycle 2,.cycle 18,.insert 3 .positive,.cycle 3,.cycle 19,.insert 2 .positive,.cycle
   4,.cycle 20,.insert 1 .positive,.cycle 5,.cycle 21,.insert 0 .positive,.cycle 6,.cycle 22,.cycle
   21,.cancel 0 0,.cycle 4,.cycle 25,.insert 3 .positive,.cycle 2,.cycle 26,.insert 2
   .positive,.cycle 3,.cycle 27,.insert 1 .positive,.cycle 4,.cycle 24,.exposeCycle 1,.cycle
   30,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 23,.exposeCycle 1,.cycle
   30,.cycle 8,.cycle 21,.braid 0 0 0,.cycle 10,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 25,.braid 0
   0 0,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 22,.exposeCycle 1,.cycle
   30,.cycle 9,.cycle 23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 18,.exposeCycle 1,.cycle
   30,.cycle 13,.cycle 19,.braid 0 0 0,.cycle 12,.cycle 21,.exposeCycle 1,.cycle 30,.cycle
   10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 30,.cycle
   14,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 19,.braid 0 0 0,.cycle 12,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle
   17,.braid 0 0 0,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 20,.exposeCycle
   1,.cycle 30,.cycle 11,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.exposeCycle
   1,.cycle 30,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 18,.braid 0 0 0,.cycle
   13,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle
   16,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle
   13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle
   15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 12,.exposeCycle
   1,.cycle 30,.cycle 19,.cycle 13,.braid 0 0 0,.cycle 18,.cycle 15,.exposeCycle 1,.cycle 30,.cycle
   16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 11,.cancel 0 0,.cycle 18,.cycle
   15,.insert 3 .positive,.cycle 16,.cycle 16,.insert 2 .positive,.cycle 17,.cycle 17,.insert 1
   .positive,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 34,.cycle 21,.cycle 15,.exposeCycle 1,.cycle
   34,.cycle 20,.cycle 13,.exposeCycle 1,.cycle 34,.cycle 22,.cycle 11,.braid 0 0 0,.cycle
   24,.cycle 13,.braid 0 0 0,.cycle 22,.cycle 15,.braid 0 0 0,.cycle 20,.cycle 14,.exposeCycle
   1,.cycle 34,.cycle 21,.cycle 12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle 13,.exposeCycle
   1,.cycle 34,.cycle 22,.cycle 8,.braid 0 0 0,.cycle 27,.cycle 7,.exposeCycle 1,.cycle 34,.cycle
   28,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle 8,.braid 0 0 0,.cycle 27,.cycle
   11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle
   12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle
   6,.braid 0 0 0,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 34,.cycle 27,.cycle 9,.exposeCycle
   1,.cycle 34,.cycle 26,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle 5,.exposeCycle
   1,.cycle 34,.cycle 30,.cycle 6,.braid 0 0 0,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 34,.cycle
   27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle 4,.cancel 0 0,.cycle 29,.cycle 3,.cancel 0
   0,.cycle 28,.cycle 2,.cancel 0 0,.cycle 27,.cycle 1,.cancel 0 0,.cycle 26,.cancel 0 0,.cycle
   1,.braid 0 0 0,.cycle 2], .trim 24 false, .fixed 4 [.cycle 1,.cycle 22,.cancel 0 0,.cycle
   22,.insert 0 .negative,.cycle 2,.cycle 23,.insert 1 .negative,.cycle 3,.cycle 24,.insert 2
   .negative,.cycle 4,.cycle 25,.insert 3 .negative,.cycle 5,.cycle 26,.cycle 25,.exposeCycle
   1,.cycle 29,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 29,.cycle 4,.cycle 27,.braid 0 0 0,.cycle
   3,.cycle 20,.braid 0 0 0,.cycle 10,.cycle 19,.exposeCycle 1,.cycle 29,.cycle 11,.cycle
   18,.exposeCycle 1,.cycle 29,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 29,.cycle 8,.cycle
   20,.braid 0 0 0,.cycle 10,.cycle 19,.exposeCycle 1,.cycle 29,.cycle 11,.cycle 23,.exposeCycle
   1,.cycle 29,.cycle 7,.cycle 22,.exposeCycle 1,.cycle 29,.cycle 8,.cycle 20,.braid 0 0 0,.cycle
   10,.cycle 24,.cancel 0 0,.cycle 4,.cycle 23,.cancel 0 0,.cycle 3,.cycle 22,.cancel 0 0,.cycle
   2,.cycle 21,.cancel 0 0,.cycle 1,.cycle 21,.insert 3 .negative,.cycle 3,.cycle 17,.exposeCycle
   1,.cycle 23,.cycle 7,.cycle 18,.exposeCycle 1,.cycle 23,.cycle 6,.cycle 19,.braid 0 0 0,.cycle
   5,.cycle 16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 7,.cycle
   19,.exposeCycle 1,.cycle 23,.cycle 5,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle
   16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 7,.cycle 14,.braid 0 0
   0,.cycle 10,.cycle 16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle 17,.exposeCycle 1,.cycle
   23,.cycle 7,.cycle 13,.exposeCycle 1,.cycle 23,.cycle 11,.cycle 14,.braid 0 0 0,.cycle 10,.cycle
   16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle 12,.braid 0 0 0,.cycle 12,.cycle 14,.exposeCycle
   1,.cycle 23,.cycle 10,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle 11,.exposeCycle
   1,.cycle 23,.cycle 13,.cycle 12,.exposeCycle 1,.cycle 23,.cycle 12,.cycle 13,.braid 0 0 0,.cycle
   11,.cycle 6,.braid 0 0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle
   4,.exposeCycle 1,.cycle 23,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 6,.braid
   0 0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle 9,.exposeCycle 1,.cycle
   23,.cycle 15,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 6,.braid 0 0 0,.cycle 18,.cycle
   10,.cancel 0 0,.cycle 12,.cycle 9,.cancel 0 0,.cycle 11,.cycle 8,.cancel 0 0,.cycle 10,.cycle
   7,.cancel 0 0,.cycle 9,.cycle 7,.insert 3 .negative,.cycle 11,.cycle 3,.cancel 0 0,.cycle
   13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]

private def path22432_10 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .braid 0 0 0, .cycle 4, .braid 0 0 7, .cycle 9, .braid 0 0 1, .cycle 2,
   .braid 0 0 0, .cycle 2, .cancel 0 0]]

private def path22432_11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 9, .exposeCycle 1, .exposeCycle 3, .exposeCycle 4,
   .cycle 2, .braid 1 1 1, .cycle 1, .braid 0 0 1, .cycle 2, .braid 0 1 1, .cycle 6, .braid 0 0 2,
   .cycle 9, .cancel 0 3]]

private def path22432_12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 6,.cycle 2,.insert 4
   .negative,.cycle 15, .cycle 10,.exposeCycle 1,.cycle 16,.cycle 1,.insert 3 .negative,.cycle
   18,.cycle 2,.insert 4 .negative,.cycle 19, .cycle 3,.cycle 1,.braid 0 0 0,.cycle 20,.exposeCycle
   1,.cycle 20,.cycle 4,.cancel 0 0,.cycle 15,.cycle 4,.insert 4 .positive,.cycle 17,.cycle
   5,.insert 3 .positive,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle 1,.braid 0 0
   0,.cycle 22,.cycle 3,.braid 0 0 0,.cycle 20,.cycle 2,.exposeCycle 1,.cycle 22,.cycle 21,.braid 0
   0 0, .cycle 3,.cycle 1,.braid 0 0 0,.cycle 22,.cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle
   4,.cancel 0 0,.cycle 17,.exposeCycle 1,.cycle 20, .cycle 1,.cycle 2,.exposeCycle 1,.cycle
   20,.cycle 19,.cycle 3,.insert 3 .negative,.cycle 20,.cycle 4,.insert 4 .negative,.cycle 21,
   .cycle 5,.cycle 2,.cancel 0 0,.cycle 21,.cycle 1,.cancel 0 0,.cycle 20,.cancel 0 0, .exposeCycle
   1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle 18, .cycle
   1,.exposeCycle 1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle 18, .cycle 1,.cycle 2,.insert 4
   .positive,.cycle 19,.braid 0 0 0, .cycle 1,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0
   0,.cycle 16,.cancel 0 0, .cycle 4,.cycle 1,.braid 0 0 0,.cycle 14,.exposeCycle 1,.cycle
   14,.cycle 3,.exposeCycle 1,.cycle 14,.cycle 12,.cycle 1,.braid 0 0 0,.cycle 14,.cycle 5,.insert
   3 .positive,.cycle 12,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 2,.exposeCycle 1,.cycle 16,.cycle
   15,.braid 0 0 0,.cycle 4], .trim 16 false, .fixed 4 [.cycle 3,.cycle 12,.cancel 0 0,.cycle
   2,.cycle 11,.cancel 0 0,.cycle 1,.cycle 10,.cancel 0 0]]

private def path22432_13 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 2 .positive,.cycle
   13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 2,.insert 4 .positive,.cycle 13,.braid 0 0 0,
   .cycle 12,.cycle 2,.cancel 0 0,.cycle 11, .cycle 12,.cycle 2,.insert 4 .positive,.cycle
   13,.braid 0 0 0, .cycle 14,.cycle 2,.insert 2 .positive,.cycle 15,.braid 0 0 0, .cycle
   16,.cancel 0 0, .cycle 15,.insert 4 .positive,.cycle 2,.cycle 16,.insert 3 .positive,.cycle
   3,.cycle 17,.insert 2 .positive,.cycle 4,.cycle 18,.insert 1 .positive,.cycle 5,.cycle
   19,.insert 0 .positive,.cycle 6,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 24,.cycle 6,.cycle
   20,.exposeCycle 1,.cycle 24,.cycle 5,.cycle 21,.braid 0 0 0,.cycle 4,.cycle 23,.exposeCycle
   1,.cycle 24,.cycle 2,.cycle 18,.exposeCycle 1,.cycle 24,.cycle 7,.cycle 19,.braid 0 0 0,.cycle
   6,.cycle 21,.exposeCycle 1,.cycle 24,.cycle 4,.cycle 22,.exposeCycle 1,.cycle 24,.cycle 3,.cycle
   17,.exposeCycle 1,.cycle 24,.cycle 8,.cycle 18,.exposeCycle 1,.cycle 24,.cycle 7,.cycle
   19,.exposeCycle 1,.cycle 24,.cycle 6,.cycle 20,.braid 0 0 0,.cycle 5,.cycle 16,.exposeCycle
   1,.cycle 24,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 24,.cycle 8,.cycle 18,.braid 0 0 0,.cycle
   7,.cycle 20,.exposeCycle 1,.cycle 24,.cycle 5,.cycle 15,.exposeCycle 1,.cycle 24,.cycle
   10,.cycle 16,.exposeCycle 1,.cycle 24,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 24,.cycle
   8,.cycle 18,.braid 0 0 0,.cycle 7,.cycle 14,.cancel 0 0,.cycle 9,.cycle 18,.insert 3
   .positive,.cycle 7,.cycle 19,.insert 2 .positive,.cycle 8,.cycle 20,.insert 1 .positive,.cycle
   9,.cycle 17,.exposeCycle 1,.cycle 28,.cycle 12,.cycle 18,.exposeCycle 1,.cycle 28,.cycle
   11,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 14,.braid 0 0 0,.cycle 15,.cycle
   16,.braid 0 0 0,.cycle 13,.cycle 18,.braid 0 0 0,.cycle 11,.cycle 17,.exposeCycle 1,.cycle
   28,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 16,.exposeCycle 1,.cycle
   28,.cycle 13,.cycle 11,.exposeCycle 1,.cycle 28,.cycle 18,.cycle 12,.braid 0 0 0,.cycle
   17,.cycle 14,.exposeCycle 1,.cycle 28,.cycle 15,.cycle 15,.exposeCycle 1,.cycle 28,.cycle
   14,.cycle 10,.cancel 0 0,.cycle 17,.cycle 14,.insert 3 .positive,.cycle 15,.cycle 15,.insert 2
   .positive,.cycle 16,.cycle 16,.insert 1 .positive,.cycle 17,.cycle 13,.exposeCycle 1,.cycle
   32,.cycle 20,.cycle 14,.exposeCycle 1,.cycle 32,.cycle 19,.cycle 12,.exposeCycle 1,.cycle
   32,.cycle 21,.cycle 10,.braid 0 0 0,.cycle 23,.cycle 12,.braid 0 0 0,.cycle 21,.cycle 14,.braid
   0 0 0,.cycle 19,.cycle 13,.exposeCycle 1,.cycle 32,.cycle 20,.cycle 11,.exposeCycle 1,.cycle
   32,.cycle 22,.cycle 12,.exposeCycle 1,.cycle 32,.cycle 21,.cycle 7,.exposeCycle 1,.cycle
   32,.cycle 26,.cycle 8,.braid 0 0 0,.cycle 25,.cycle 10,.exposeCycle 1,.cycle 32,.cycle 23,.cycle
   11,.exposeCycle 1,.cycle 32,.cycle 22,.cycle 6,.braid 0 0 0,.cycle 27,.cycle 8,.exposeCycle
   1,.cycle 32,.cycle 25,.cycle 9,.exposeCycle 1,.cycle 32,.cycle 24,.cycle 10,.exposeCycle
   1,.cycle 32,.cycle 23,.cycle 5,.exposeCycle 1,.cycle 32,.cycle 28,.cycle 6,.braid 0 0 0,.cycle
   27,.cycle 8,.exposeCycle 1,.cycle 32,.cycle 25,.cycle 9,.exposeCycle 1,.cycle 32,.cycle
   24,.cycle 4,.cancel 0 0,.cycle 27,.cycle 3,.cancel 0 0,.cycle 26,.cycle 2,.cancel 0 0,.cycle
   25,.cycle 1,.cancel 0 0,.cycle 24,.cancel 0 0,.cycle 1,.cycle 1], .trim 22 false, .fixed 4
   [.cycle 22,.insert 0 .negative,.cycle 2,.cycle 23,.insert 1 .negative,.cycle 3,.cycle 24,.insert
   2 .negative,.cycle 4,.cycle 25,.insert 3 .negative,.cycle 5,.cycle 26,.cycle 25,.exposeCycle
   1,.cycle 29,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 29,.cycle 4,.cycle 27,.braid 0 0 0,.cycle
   3,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle
   27,.exposeCycle 1,.cycle 29,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle
   24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle 22,.braid 0 0
   0,.cycle 8,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.exposeCycle 1,.cycle 29,.cycle
   5,.cycle 21,.exposeCycle 1,.cycle 29,.cycle 9,.cycle 22,.braid 0 0 0,.cycle 8,.cycle
   24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 20,.braid 0 0 0,.cycle 10,.cycle 22,.exposeCycle
   1,.cycle 29,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle 15,.braid 0 0 0,.cycle
   15,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 13,.exposeCycle 1,.cycle 29,.cycle
   17,.cycle 17,.exposeCycle 1,.cycle 29,.cycle 13,.cycle 15,.braid 0 0 0,.cycle 15,.cycle
   14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 18,.exposeCycle 1,.cycle 29,.cycle 12,.cycle
   17,.exposeCycle 1,.cycle 29,.cycle 13,.cycle 15,.braid 0 0 0,.cycle 15,.cycle 19,.cancel 0
   0,.cycle 9,.cycle 18,.cancel 0 0,.cycle 8,.cycle 17,.cancel 0 0,.cycle 7,.cycle 16,.cancel 0
   0,.cycle 6,.cycle 16,.insert 3 .negative,.cycle 8,.cycle 12,.exposeCycle 1,.cycle 23,.cycle
   12,.cycle 13,.exposeCycle 1,.cycle 23,.cycle 11,.cycle 14,.braid 0 0 0,.cycle 10,.cycle 7,.braid
   0 0 0,.cycle 17,.cycle 6,.exposeCycle 1,.cycle 23,.cycle 18,.cycle 5,.exposeCycle 1,.cycle
   23,.cycle 19,.cycle 9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 7,.braid 0 0 0,.cycle 17,.cycle
   6,.exposeCycle 1,.cycle 23,.cycle 18,.cycle 10,.exposeCycle 1,.cycle 23,.cycle 14,.cycle
   9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 7,.braid 0 0 0,.cycle 17,.cycle 11,.cancel 0
   0,.cycle 11,.cycle 10,.cancel 0 0,.cycle 10,.cycle 9,.cancel 0 0,.cycle 9,.cycle 8,.cancel 0
   0,.cycle 8,.cycle 8,.insert 3 .negative,.cycle 10,.cycle 4,.exposeCycle 1,.cycle 17,.cycle
   14,.cycle 5,.exposeCycle 1,.cycle 17,.cycle 13,.cycle 6,.braid 0 0 0,.cycle 12,.cycle 3,.cancel
   0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]

private def path22432_14 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .exposeCycle 8, .cycle 9, .exposeCycle 1, .exposeCycle 3, .exposeCycle 5,
   .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 9, .braid 1 1 1, .cycle 9, .braid 0 0 2,
   .cycle 10, .cancel 0 2]]

private def path22432_15 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.cycle 2,.insert 2 .negative,.cycle 13,.braid 0 0 0, .cycle 3,.exposeCycle
   1,.cycle 14, .cycle 1,.cycle 2,.insert 2 .negative,.cycle 15,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 2,.insert 4 .negative,.cycle 15,.braid 0 0 0, .cycle 9,.braid 0 0 0, .cycle 3,.cycle
   2,.insert 3 .negative,.cycle 17,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 1,.cancel 0 0, .cycle
   15,.insert 4 .negative,.cycle 2,.cycle 16,.insert 3 .negative,.cycle 3,.cycle 17,.insert 2
   .negative,.cycle 4,.cycle 18,.insert 1 .negative,.cycle 5,.cycle 19,.insert 0 .negative,.cycle
   6,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 24,.cycle 6,.cycle 20,.braid 0 0 0,.cycle 5,.cycle
   22,.exposeCycle 1,.cycle 24,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 24,.cycle 2,.cycle
   18,.cancel 0 0,.cycle 5,.cycle 17,.cancel 0 0,.cycle 4,.cycle 20,.insert 3 .negative,.cycle
   3,.cycle 21,.insert 2 .negative,.cycle 4,.cycle 22,.insert 1 .negative,.cycle 5,.cycle
   23,.insert 0 .negative,.cycle 6,.cycle 19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle
   20,.exposeCycle 1,.cycle 28,.cycle 9,.cycle 21,.braid 0 0 0,.cycle 8,.cycle 18,.exposeCycle
   1,.cycle 28,.cycle 11,.cycle 19,.braid 0 0 0,.cycle 10,.cycle 21,.exposeCycle 1,.cycle 28,.cycle
   8,.cycle 17,.braid 0 0 0,.cycle 12,.cycle 19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle
   20,.exposeCycle 1,.cycle 28,.cycle 9,.cycle 15,.braid 0 0 0,.cycle 14,.cycle 14,.exposeCycle
   1,.cycle 28,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 28,.cycle 12,.cycle 15,.braid 0 0 0,.cycle
   14,.cycle 18,.exposeCycle 1,.cycle 28,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 28,.cycle
   12,.cycle 19,.exposeCycle 1,.cycle 28,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 28,.cycle
   11,.cycle 13,.braid 0 0 0,.cycle 16,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle
   16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 17,.exposeCycle 1,.cycle 28,.cycle 12,.cycle
   12,.exposeCycle 1,.cycle 28,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle
   14,.braid 0 0 0,.cycle 15,.cycle 16,.exposeCycle 1,.cycle 28,.cycle 13,.cycle 11,.exposeCycle
   1,.cycle 28,.cycle 18,.cycle 12,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 28,.cycle
   15,.cycle 15,.exposeCycle 1,.cycle 28,.cycle 14,.cycle 10,.exposeCycle 1,.cycle 28,.cycle
   19,.cycle 11,.exposeCycle 1,.cycle 28,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 28,.cycle
   17,.cycle 13,.braid 0 0 0,.cycle 16,.cycle 9,.exposeCycle 1,.cycle 28,.cycle 20,.cycle
   10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle 11,.braid 0 0 0,.cycle 18,.cycle 13,.exposeCycle
   1,.cycle 28,.cycle 16,.cycle 8,.exposeCycle 1,.cycle 28,.cycle 21,.cycle 9,.exposeCycle 1,.cycle
   28,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 28,.cycle 19,.cycle 11,.braid 0 0 0,.cycle
   18,.cycle 7,.cancel 0 0,.cycle 20,.cycle 6,.cancel 0 0,.cycle 19,.cycle 9,.insert 3
   .negative,.cycle 18,.cycle 10,.insert 2 .negative,.cycle 19,.cycle 11,.insert 1 .negative,.cycle
   20,.cycle 12,.insert 0 .negative,.cycle 21,.cycle 8,.exposeCycle 1,.cycle 32,.cycle 25,.cycle
   9,.exposeCycle 1,.cycle 32,.cycle 24,.cycle 10,.braid 0 0 0,.cycle 23,.cycle 7,.exposeCycle
   1,.cycle 32,.cycle 26,.cycle 8,.braid 0 0 0,.cycle 25,.cycle 10,.exposeCycle 1,.cycle 32,.cycle
   23,.cycle 6,.braid 0 0 0,.cycle 27,.cycle 8,.exposeCycle 1,.cycle 32,.cycle 25,.cycle
   9,.exposeCycle 1,.cycle 32,.cycle 24,.cycle 4,.cancel 0 0,.cycle 27,.cycle 3,.cancel 0 0,.cycle
   26,.cycle 2,.cancel 0 0,.cycle 25,.cycle 1,.cancel 0 0,.cycle 24,.cancel 0 0,.cycle 12,.braid 0
   0 0,.cycle 2], .trim 22 false, .fixed 4 [.cycle 1,.cycle 20,.cancel 0 0,.cycle 20,.insert 0
   .positive,.cycle 2,.cycle 21,.insert 1 .positive,.cycle 3,.cycle 22,.insert 2 .positive,.cycle
   4,.cycle 23,.insert 3 .positive,.cycle 5,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 27,.cycle
   5,.cycle 24,.braid 0 0 0,.cycle 4,.cycle 26,.exposeCycle 1,.cycle 27,.cycle 2,.cycle
   22,.exposeCycle 1,.cycle 27,.cycle 6,.cycle 23,.exposeCycle 1,.cycle 27,.cycle 5,.cycle
   24,.braid 0 0 0,.cycle 4,.cycle 21,.braid 0 0 0,.cycle 7,.cycle 23,.exposeCycle 1,.cycle
   27,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 27,.cycle 4,.cycle 20,.exposeCycle 1,.cycle
   27,.cycle 8,.cycle 21,.braid 0 0 0,.cycle 7,.cycle 23,.exposeCycle 1,.cycle 27,.cycle 5,.cycle
   19,.braid 0 0 0,.cycle 9,.cycle 21,.exposeCycle 1,.cycle 27,.cycle 7,.cycle 22,.exposeCycle
   1,.cycle 27,.cycle 6,.cycle 14,.braid 0 0 0,.cycle 14,.cycle 13,.exposeCycle 1,.cycle 27,.cycle
   15,.cycle 12,.exposeCycle 1,.cycle 27,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 27,.cycle
   12,.cycle 14,.braid 0 0 0,.cycle 14,.cycle 13,.exposeCycle 1,.cycle 27,.cycle 15,.cycle
   17,.exposeCycle 1,.cycle 27,.cycle 11,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle
   14,.braid 0 0 0,.cycle 14,.cycle 18,.cancel 0 0,.cycle 8,.cycle 17,.cancel 0 0,.cycle 7,.cycle
   16,.cancel 0 0,.cycle 6,.cycle 11,.exposeCycle 1,.cycle 21,.cycle 11,.cycle 12,.exposeCycle
   1,.cycle 21,.cycle 10,.cycle 13,.braid 0 0 0,.cycle 9,.cycle 6,.braid 0 0 0,.cycle 16,.cycle
   5,.exposeCycle 1,.cycle 21,.cycle 17,.cycle 4,.exposeCycle 1,.cycle 21,.cycle 18,.cycle
   8,.exposeCycle 1,.cycle 21,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 16,.cycle 5,.exposeCycle
   1,.cycle 21,.cycle 17,.cycle 9,.exposeCycle 1,.cycle 21,.cycle 13,.cycle 8,.exposeCycle 1,.cycle
   21,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 16,.cycle 10,.cancel 0 0,.cycle 10,.cycle 9,.cancel 0
   0,.cycle 9,.cycle 8,.cancel 0 0,.cycle 8,.cycle 3,.cancel 0 0,.cycle 11,.cycle 2,.cancel 0
   0,.cycle 10,.cycle 1,.cancel 0 0,.cycle 9,.cancel 0 0]]

private def shortenings22432 : ShorteningTable 5 :=
  [([p 0,m 1,p 0,m 3,m 2,p 4,m 3,p 2,p 2,m 1,p 2,m 3,p 4], path22432_0),
   ([p 0,m 1,p 0,m 2,p 4,m 3,p 2,p 2,m 1,p 2,m 3,p 4,m 3], path22432_1),
   ([p 0,m 1,p 0,m 2,m 3,p 2,m 1,p 4,p 3,m 2,p 3,p 2,p 4], path22432_2),
   ([p 0,m 1,p 0,p 2,p 3,m 2,m 1,p 3,p 2,p 4,m 3,m 2,p 4], path22432_3),
   ([p 0,m 1,p 0,m 2,m 4,p 3,p 2,m 1,p 2,p 2,m 3,m 4,p 3], path22432_4),
   ([p 0,m 1,p 0,m 2,m 1,m 4,p 3,m 2,p 3,p 2,m 4,p 3,p 2], path22432_5),
   ([p 0,m 1,p 0,m 2,m 1,p 3,p 2,m 4,p 3,m 2,p 3,p 2,m 4], path22432_6),
   ([p 0,m 1,p 0,m 2,m 1,p 3,m 2,p 3,p 2,m 4,p 3,p 2,m 4], path22432_7),
   ([p 0,m 1,p 0,p 2,m 1,p 2,m 3,p 4,m 3,m 2,p 4,m 3,p 2], path22432_8),
   ([p 0,m 1,p 0,p 2,m 1,p 2,m 3,p 4,m 3,p 2,p 4,p 3,m 2], path22432_9),
   ([p 0,m 1,p 0,p 2,m 1,p 2,p 3,p 4,m 3,m 2,p 4,m 3,m 2], path22432_10),
   ([p 0,m 1,p 0,p 2,m 1,m 3,m 2,p 4,m 3,p 2,p 2,p 4,p 3], path22432_11),
   ([p 0,m 1,p 0,p 2,m 1,p 3,p 2,p 4,m 3,m 2,m 2,p 4,m 3], path22432_12),
   ([p 0,m 1,p 0,p 2,m 1,m 3,m 2,m 2,p 4,m 3,p 2,p 4,p 3], path22432_13),
   ([p 0,m 1,p 0,p 2,m 1,p 3,p 2,p 2,p 4,m 3,m 2,p 4,m 3], path22432_14),
   ([p 0,m 1,p 0,p 2,m 1,p 2,p 2,m 3,p 4,m 3,m 2,p 4,m 3], path22432_15)]

private theorem shortenings22432_checked : checkShorteningTable shortenings22432 = true := by
  decide +kernel

def finish22432 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings22432 w

theorem finish22432_sound (w : BraidWord 5) (accepted : finish22432 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings22432 shortenings22432_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
