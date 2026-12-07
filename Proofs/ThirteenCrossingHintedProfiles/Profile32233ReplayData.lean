import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def replay0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay1 : List BraidMarkovReplay.Edit :=
  [.flype 4 2 6 false, .flype 9 2 3 true, .fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4,
   .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0], .flype 3 2 6 false, .fixed 5 [.cycle 8, .exposeCycle 5,
   .cycle 1, .exposeCycle 4, .exposeCycle 4, .cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1,
   .braid 0 0 8], .trim 1 true]

private def replay3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11, .braid 0 0 4, .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0 5, .cycle 11,
   .braid 1 1 1], .trim 1 false]

private def replay4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0], .flype 4 2 7 false, .fixed 5 [.cycle 8, .braid 4 4 4, .cycle
   6, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]

private def replay6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11, .cancel 1 5]]

private def replay7 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 2,
   .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .exposeCycle 3, .exposeCycle 3, .exposeCycle 3, .cycle 2,
   .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 5], .trim 1 true]

private def replay9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]

private def replay10 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1,
   .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .exposeCycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle
   12, .exposeCycle 1, .braid 0 0 6], .trim 1 true]

private def replay12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 7, .braid 1 1 1, .cycle 3, .exposeCycle 6, .cycle 2,
   .braid 4 4 5, .cycle 6, .braid 0 0 3, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay13 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.exposeCycle 4, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7,
   .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay14 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 12,
   .exposeCycle 1, .braid 0 0 7], .trim 1 true]

private def replay15 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 6, .braid 1 1 1, .cycle 6, .braid 4 4 5, .cycle 6,
   .braid 0 0 2, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay16 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]

private def replay17 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 3,
   .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 10, .braid 0 0 1, .cycle 2,
   .braid 1 1 7], .trim 1 true]

private def replay18 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6], .flype 7 2 5 false, .fixed 5 [.cycle 11, .braid 1 1 1, .cycle 8,
   .exposeCycle 5], .flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 6, .braid 1 1 5, .cycle 10,
   .braid 1 1 1, .cycle 2, .braid 1 1 7], .trim 1 true]

private def replay19 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
   0 0 0], .trim 1 true]

private def replay20 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0
   8], .trim 1 true]

private def replay21 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .braid 2 2 2, .cycle 4, .braid 0 1 2,
   .cycle 3, .braid 0 0 4, .cycle 6, .braid 0 0 2, .cycle 9, .cancel 0 3]]

private def replay22 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 1 1 1, .cycle 6, .braid 0 0 5], .flype 3 2 3 true, .fixed 5 [.braid 0
   0 0, .cycle 6, .braid 1 1 5, .cycle 10, .braid 1 1 1, .cycle 10, .cancel 0 2]]

private def replay23 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 12, .cancel 0 6]]

private def replay24 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6, .cycle 5, .braid 1 1 1, .cycle 8, .exposeCycle 5], .flype 0 2 3 true,
   .fixed 5 [.braid 0 0 0, .cycle 6, .braid 1 1 5, .cycle 10, .braid 1 1 1, .cycle 2, .braid 1 1
   7], .trim 1 true]

private def replay25 : List BraidMarkovReplay.Edit :=
  [.flype 7 2 5 false, .fixed 5 [.cycle 11, .braid 1 1 1, .cycle 7, .cancel 0 5]]

private def replay26 : List BraidMarkovReplay.Edit :=
  [.flype 7 2 5 false, .fixed 5 [.cycle 11, .braid 1 1 1, .cycle 8, .exposeCycle 5], .flype 0 2 3
   true, .fixed 5 [.braid 0 0 0, .cycle 6, .braid 1 1 5, .cycle 10, .braid 1 1 1, .cycle 2, .braid
   1 1 7], .trim 1 true]

private def replay27 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]

private def replay28 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 1 1 1, .cycle 7, .cancel 0 5]]

private def replay29 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 1 1 1], .flype 8 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 7, .braid 1
   1 4, .cycle 7, .exposeCycle 4, .cycle 2, .braid 1 1 1, .cycle 2, .braid 1 1 7], .trim 1 true]

private def replay30 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6, .exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 3,
   .exposeCycle 1, .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 10, .braid 0 0 1, .cycle 2,
   .braid 1 1 7], .trim 1 true]

private def replay31 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 1,
   .exposeCycle 2, .cycle 1, .braid 0 0 5, .cycle 10, .braid 0 0 1, .cycle 2, .braid 1 1 7], .trim
   1 true]

private def replay32 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 7, .braid 5 5 5], .trim 1 true]

private def replay33 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 12, .braid 1 1 1, .cycle 2, .exposeCycle 3,
   .braid 1 3 4, .cycle 1, .braid 0 0 4], .trim 1 false]

private def replay34 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 1, .exposeCycle 2, .cycle 1,
   .braid 0 0 5, .cycle 10, .braid 0 0 1, .cycle 2, .braid 1 1 7], .trim 1 true]

private def replay35 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 9,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 4
   .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 2,.cycle 2,.insert 1 .positive,.cycle
   15,.braid 0 0 0, .cycle 6,.cycle 2,.insert 3 .positive,.cycle 17,.braid 0 0 0, .cycle 18,.cycle
   2,.insert 1 .positive,.cycle 19,.braid 0 0 0, .cycle 20,.cancel 0 0, .cycle 16,.cycle 2,.cancel
   0 0,.cycle 15], .flype 14 3 4 true, .fixed 5 [.cycle 2,.insert 0 .positive,.cycle 17,.braid 0 0
   0, .cycle 3,.cancel 0 0, .cycle 1,.exposeCycle 1,.cycle 16, .cycle 1,.insert 1 .negative, .cycle
   17,.exposeCycle 1,.cycle 18, .cycle 1,.insert 1 .negative, .cycle 21,.insert 0 .negative,.cycle
   2,.cycle 22,.insert 1 .negative,.cycle 3,.cycle 23,.insert 2 .negative,.cycle 4,.cycle
   24,.insert 3 .negative,.cycle 5,.cycle 25,.insert 4 .negative,.cycle 6,.cycle 26,.cycle
   25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 26,.braid 0 0 0,.cycle 5,.cycle 28,.exposeCycle
   1,.cycle 30,.cycle 3,.cycle 29,.exposeCycle 1,.cycle 30,.cycle 2,.cycle 22,.braid 0 0 0,.cycle
   9,.cycle 24,.cancel 0 0,.cycle 5,.cycle 23,.cancel 0 0,.cycle 4,.cycle 23,.insert 1
   .negative,.cycle 6,.cycle 24,.insert 2 .negative,.cycle 7,.cycle 25,.insert 3 .negative,.cycle
   8,.cycle 26,.insert 4 .negative,.cycle 9,.cycle 21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle
   20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle 22,.exposeCycle 1,.cycle 34,.cycle 13,.cycle
   23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle 24,.braid 0 0 0,.cycle 11,.cycle 21,.exposeCycle
   1,.cycle 34,.cycle 14,.cycle 22,.braid 0 0 0,.cycle 13,.cycle 24,.exposeCycle 1,.cycle 34,.cycle
   11,.cycle 19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 20,.exposeCycle 1,.cycle 34,.cycle
   15,.cycle 21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle 22,.braid 0 0 0,.cycle 13,.cycle
   18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle 17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle
   19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle
   21,.braid 0 0 0,.cycle 14,.cycle 18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle 19,.braid 0 0
   0,.cycle 16,.cycle 21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle 16,.exposeCycle 1,.cycle
   34,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 18,.exposeCycle 1,.cycle
   34,.cycle 17,.cycle 19,.braid 0 0 0,.cycle 16,.cycle 15,.exposeCycle 1,.cycle 34,.cycle
   20,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 34,.cycle
   18,.cycle 18,.braid 0 0 0,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 34,.cycle 21,.cycle
   13,.exposeCycle 1,.cycle 34,.cycle 22,.cycle 12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle
   15,.exposeCycle 1,.cycle 34,.cycle 20,.cycle 16,.braid 0 0 0,.cycle 19,.cycle 14,.braid 0 0
   0,.cycle 21,.cycle 18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle 16,.exposeCycle 1,.cycle
   34,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 13,.exposeCycle 1,.cycle
   34,.cycle 22,.cycle 14,.braid 0 0 0,.cycle 21,.cycle 16,.exposeCycle 1,.cycle 34,.cycle
   19,.cycle 9,.braid 0 0 0,.cycle 26,.cycle 11,.cancel 0 0,.cycle 22,.cycle 10,.cancel 0 0,.cycle
   21,.cycle 10,.insert 1 .negative,.cycle 23,.cycle 11,.insert 2 .negative,.cycle 24,.cycle
   12,.insert 3 .negative,.cycle 25,.cycle 13,.insert 4 .negative,.cycle 26,.cycle 6,.braid 0 0
   0,.cycle 33,.cycle 8,.cancel 0 0,.cycle 29,.cycle 7,.cancel 0 0,.cycle 28,.cycle 7,.insert 1
   .negative,.cycle 30,.cycle 8,.insert 2 .negative,.cycle 31,.cycle 9,.insert 3 .negative,.cycle
   32,.cycle 10,.insert 4 .negative,.cycle 33,.cycle 5,.braid 0 0 0,.cycle 38,.cycle 7,.exposeCycle
   1,.cycle 42,.cycle 36,.cycle 8,.exposeCycle 1,.cycle 42,.cycle 35,.cycle 9,.exposeCycle 1,.cycle
   42,.cycle 34,.cycle 4,.cancel 0 0,.cycle 37,.cycle 3,.cancel 0 0,.cycle 36,.cycle 2,.cancel 0
   0,.cycle 35,.cycle 1,.cancel 0 0,.cycle 34,.cancel 0 0,.cycle 1], .trim 32 true, .fixed 4
   [.cycle 32,.insert 3 .positive,.cycle 2,.cycle 33,.insert 2 .positive,.cycle 3,.cycle 34,.insert
   1 .positive,.cycle 4,.cycle 35,.insert 0 .positive,.cycle 5,.cycle 36,.cycle 35,.exposeCycle
   1,.cycle 39,.cycle 5,.cycle 36,.exposeCycle 1,.cycle 39,.cycle 4,.cycle 37,.braid 0 0 0,.cycle
   3,.cycle 34,.cancel 0 0,.cycle 4,.cycle 33,.cancel 0 0,.cycle 3,.cycle 32,.cancel 0 0,.cycle
   2,.cycle 27,.braid 0 0 0,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle
   29,.exposeCycle 1,.cycle 33,.cycle 5,.cycle 27,.braid 0 0 0,.cycle 7,.cycle 25,.braid 0 0
   0,.cycle 9,.cycle 30,.exposeCycle 1,.cycle 33,.cycle 4,.cycle 29,.exposeCycle 1,.cycle 33,.cycle
   5,.cycle 27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle
   24,.braid 0 0 0,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 26,.exposeCycle
   1,.cycle 33,.cycle 8,.cycle 24,.braid 0 0 0,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 12,.cycle
   27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle
   24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle
   21,.braid 0 0 0,.cycle 13,.cycle 23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 24,.exposeCycle
   1,.cycle 33,.cycle 10,.cycle 20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle 19,.exposeCycle
   1,.cycle 33,.cycle 15,.cycle 21,.braid 0 0 0,.cycle 13,.cycle 23,.exposeCycle 1,.cycle 33,.cycle
   11,.cycle 20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle 21,.braid 0 0 0,.cycle 13,.cycle
   18,.exposeCycle 1,.cycle 33,.cycle 16,.cycle 19,.braid 0 0 0,.cycle 15,.cycle 21,.exposeCycle
   1,.cycle 33,.cycle 13,.cycle 17,.cancel 0 0,.cycle 15,.cycle 16,.cancel 0 0,.cycle 14,.cycle
   15,.cancel 0 0,.cycle 13,.cycle 10,.cancel 0 0,.cycle 16,.cycle 9,.cancel 0 0,.cycle 15,.cycle
   8,.cancel 0 0,.cycle 14,.cycle 3,.cancel 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 16,.cycle
   1,.cancel 0 0,.cycle 15,.cancel 0 0], .fixed 4 [.cycle 5,.cycle 1,.braid 0 0 0,.cycle 13],
   .fixed 4 [.cycle 3,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 10]]

private def replay36 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 9,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 3,.cycle 2,.insert 4
   .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 2,.cycle 2,.insert 1 .positive,.cycle
   15,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle
   4,.insert 1 .positive,.cycle 15,.cycle 5,.insert 0 .positive,.cycle 16,.cycle 3,.braid 0 0
   0,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.exposeCycle 1,.cycle 20,.cycle
   18,.exposeCycle 1,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 20, .cycle 9,.cycle 2,.insert 3
   .negative,.cycle 21, .cycle 22,.exposeCycle 1,.cycle 22,.cycle 1,.insert 2 .negative,.cycle
   24,.cycle 2,.insert 3 .negative,.cycle 25, .cycle 24,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle
   26,.cycle 25,.cycle 1,.exposeCycle 1,.cycle 26,.cycle 26,.exposeCycle 1,.cycle 26,.cycle
   3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle 4,.exposeCycle 1,.cycle 26,.cycle 23,.cycle
   6,.insert 1 .positive,.cycle 23,.cycle 7,.insert 0 .positive,.cycle 24,.cycle 5,.braid 0 0
   0,.cycle 26,.cycle 4,.exposeCycle 1,.cycle 30,.cycle 27,.cycle 5,.exposeCycle 1,.cycle 30,.cycle
   26,.cycle 2,.braid 0 0 0,.cycle 29,.cycle 4,.exposeCycle 1,.cycle 30,.cycle 27,.cycle
   1,.exposeCycle 1,.cycle 30,.cycle 30,.cycle 2,.braid 0 0 0,.cycle 29, .cycle 31,.insert 0
   .negative,.cycle 2,.cycle 32,.insert 1 .negative,.cycle 3,.cycle 33,.insert 2 .negative,.cycle
   4,.cycle 34,.insert 3 .negative,.cycle 5,.cycle 35,.insert 4 .negative,.cycle 6,.cycle 36,.cycle
   32,.braid 0 0 0,.cycle 9,.cycle 31,.exposeCycle 1,.cycle 40,.cycle 10,.cycle 34,.exposeCycle
   1,.cycle 40,.cycle 7,.cycle 32,.braid 0 0 0,.cycle 9,.cycle 35,.cancel 0 0,.cycle 4,.cycle
   34,.cancel 0 0,.cycle 3,.cycle 33,.cancel 0 0,.cycle 2,.cycle 33,.insert 2 .negative,.cycle
   4,.cycle 34,.insert 3 .negative,.cycle 5,.cycle 35,.insert 4 .negative,.cycle 6,.cycle
   30,.cancel 0 0,.cycle 9,.cycle 30,.insert 0 .negative,.cycle 11,.cycle 31,.insert 1
   .negative,.cycle 12,.cycle 32,.insert 2 .negative,.cycle 13,.cycle 33,.insert 3 .negative,.cycle
   14,.cycle 34,.insert 4 .negative,.cycle 15,.cycle 29,.cancel 0 0,.cycle 18,.cycle 29,.insert 0
   .negative,.cycle 20,.cycle 30,.insert 1 .negative,.cycle 21,.cycle 31,.insert 2 .negative,.cycle
   22,.cycle 32,.insert 3 .negative,.cycle 23,.cycle 33,.insert 4 .negative,.cycle 24,.cycle
   28,.cancel 0 0,.cycle 27,.cycle 28,.insert 0 .negative,.cycle 29,.cycle 29,.insert 1
   .negative,.cycle 30,.cycle 30,.insert 2 .negative,.cycle 31,.cycle 31,.insert 3 .negative,.cycle
   32,.cycle 32,.insert 4 .negative,.cycle 33,.cycle 27,.exposeCycle 1,.cycle 64,.cycle 38,.cycle
   26,.exposeCycle 1,.cycle 64,.cycle 39,.cycle 28,.exposeCycle 1,.cycle 64,.cycle 37,.cycle
   29,.exposeCycle 1,.cycle 64,.cycle 36,.cycle 30,.braid 0 0 0,.cycle 35,.cycle 27,.exposeCycle
   1,.cycle 64,.cycle 38,.cycle 28,.braid 0 0 0,.cycle 37,.cycle 30,.exposeCycle 1,.cycle 64,.cycle
   35,.cycle 25,.exposeCycle 1,.cycle 64,.cycle 40,.cycle 26,.exposeCycle 1,.cycle 64,.cycle
   39,.cycle 27,.exposeCycle 1,.cycle 64,.cycle 38,.cycle 28,.braid 0 0 0,.cycle 37,.cycle
   24,.exposeCycle 1,.cycle 64,.cycle 41,.cycle 23,.exposeCycle 1,.cycle 64,.cycle 42,.cycle
   25,.exposeCycle 1,.cycle 64,.cycle 40,.cycle 26,.exposeCycle 1,.cycle 64,.cycle 39,.cycle
   27,.braid 0 0 0,.cycle 38,.cycle 24,.exposeCycle 1,.cycle 64,.cycle 41,.cycle 25,.braid 0 0
   0,.cycle 40,.cycle 27,.exposeCycle 1,.cycle 64,.cycle 38,.cycle 22,.exposeCycle 1,.cycle
   64,.cycle 43,.cycle 23,.exposeCycle 1,.cycle 64,.cycle 42,.cycle 24,.exposeCycle 1,.cycle
   64,.cycle 41,.cycle 25,.braid 0 0 0,.cycle 40,.cycle 21,.exposeCycle 1,.cycle 64,.cycle
   44,.cycle 22,.exposeCycle 1,.cycle 64,.cycle 43,.cycle 23,.exposeCycle 1,.cycle 64,.cycle
   42,.cycle 24,.braid 0 0 0,.cycle 41,.cycle 20,.exposeCycle 1,.cycle 64,.cycle 45,.cycle
   21,.exposeCycle 1,.cycle 64,.cycle 44,.cycle 22,.braid 0 0 0,.cycle 43,.cycle 24,.exposeCycle
   1,.cycle 64,.cycle 41,.cycle 19,.exposeCycle 1,.cycle 64,.cycle 46,.cycle 18,.exposeCycle
   1,.cycle 64,.cycle 47,.cycle 20,.exposeCycle 1,.cycle 64,.cycle 45,.cycle 21,.braid 0 0 0,.cycle
   44,.cycle 19,.braid 0 0 0,.cycle 46,.cycle 17,.braid 0 0 0,.cycle 48,.cycle 19,.exposeCycle
   1,.cycle 64,.cycle 46,.cycle 21,.exposeCycle 1,.cycle 64,.cycle 44,.cycle 23,.exposeCycle
   1,.cycle 64,.cycle 42,.cycle 22,.exposeCycle 1,.cycle 64,.cycle 43,.cycle 20,.exposeCycle
   1,.cycle 64,.cycle 45,.cycle 21,.exposeCycle 1,.cycle 64,.cycle 44,.cycle 16,.exposeCycle
   1,.cycle 64,.cycle 49,.cycle 17,.braid 0 0 0,.cycle 48,.cycle 19,.exposeCycle 1,.cycle 64,.cycle
   46,.cycle 20,.exposeCycle 1,.cycle 64,.cycle 45,.cycle 15,.exposeCycle 1,.cycle 64,.cycle
   50,.cycle 16,.exposeCycle 1,.cycle 64,.cycle 49,.cycle 17,.braid 0 0 0,.cycle 48,.cycle
   19,.exposeCycle 1,.cycle 64,.cycle 46,.cycle 12,.braid 0 0 0,.cycle 53,.cycle 14,.cancel 0
   0,.cycle 49,.cycle 14,.insert 2 .negative,.cycle 51,.cycle 15,.insert 3 .negative,.cycle
   52,.cycle 16,.insert 4 .negative,.cycle 53,.cycle 7,.braid 0 0 0,.cycle 62,.cycle 6,.exposeCycle
   1,.cycle 68,.cycle 63,.cycle 5,.exposeCycle 1,.cycle 68,.cycle 64,.cycle 9,.exposeCycle 1,.cycle
   68,.cycle 60,.cycle 7,.braid 0 0 0,.cycle 62,.cycle 6,.exposeCycle 1,.cycle 68,.cycle 63,.cycle
   10,.exposeCycle 1,.cycle 68,.cycle 59,.cycle 9,.exposeCycle 1,.cycle 68,.cycle 60,.cycle
   7,.braid 0 0 0,.cycle 62,.cycle 11,.cancel 0 0,.cycle 56,.cycle 10,.cancel 0 0,.cycle 55,.cycle
   9,.cancel 0 0,.cycle 54,.cycle 9,.insert 4 .negative,.cycle 56,.cycle 4,.cancel 0 0,.cycle
   59,.cycle 3,.cancel 0 0,.cycle 58,.cycle 2,.cancel 0 0,.cycle 57,.cycle 1,.cancel 0 0,.cycle
   56,.cancel 0 0,.cycle 55,.insert 0 .negative,.cycle 2,.cycle 56,.insert 1 .negative,.cycle
   3,.cycle 57,.insert 2 .negative,.cycle 4,.cycle 58,.insert 3 .negative,.cycle 5,.cycle
   59,.insert 4 .negative,.cycle 6,.cycle 60,.cycle 59,.exposeCycle 1,.cycle 64,.cycle 6,.cycle
   58,.exposeCycle 1,.cycle 64,.cycle 7,.cycle 57,.exposeCycle 1,.cycle 64,.cycle 8,.cycle
   60,.exposeCycle 1,.cycle 64,.cycle 5,.cycle 59,.exposeCycle 1,.cycle 64,.cycle 6,.cycle
   61,.exposeCycle 1,.cycle 64,.cycle 4,.cycle 62,.braid 0 0 0,.cycle 3,.cycle 60,.braid 0 0
   0,.cycle 5,.cycle 62,.exposeCycle 1,.cycle 64,.cycle 3,.cycle 58,.braid 0 0 0,.cycle 7,.cycle
   60,.exposeCycle 1,.cycle 64,.cycle 5,.cycle 61,.exposeCycle 1,.cycle 64,.cycle 4,.cycle
   56,.exposeCycle 1,.cycle 64,.cycle 9,.cycle 57,.exposeCycle 1,.cycle 64,.cycle 8,.cycle
   58,.braid 0 0 0,.cycle 7,.cycle 60,.exposeCycle 1,.cycle 64,.cycle 5,.cycle 55,.exposeCycle
   1,.cycle 64,.cycle 10,.cycle 56,.exposeCycle 1,.cycle 64,.cycle 9,.cycle 57,.exposeCycle
   1,.cycle 64,.cycle 8,.cycle 58,.braid 0 0 0,.cycle 7,.cycle 49,.braid 0 0 0,.cycle 16,.cycle
   48,.exposeCycle 1,.cycle 64,.cycle 17,.cycle 47,.exposeCycle 1,.cycle 64,.cycle 18,.cycle
   46,.exposeCycle 1,.cycle 64,.cycle 19,.cycle 51,.exposeCycle 1,.cycle 64,.cycle 14,.cycle
   49,.braid 0 0 0,.cycle 16,.cycle 48,.exposeCycle 1,.cycle 64,.cycle 17,.cycle 47,.exposeCycle
   1,.cycle 64,.cycle 18,.cycle 52,.exposeCycle 1,.cycle 64,.cycle 13,.cycle 51,.exposeCycle
   1,.cycle 64,.cycle 14,.cycle 49,.braid 0 0 0,.cycle 16,.cycle 48,.exposeCycle 1,.cycle 64,.cycle
   17,.cycle 53,.exposeCycle 1,.cycle 64,.cycle 12,.cycle 52,.exposeCycle 1,.cycle 64,.cycle
   13,.cycle 51,.exposeCycle 1,.cycle 64,.cycle 14,.cycle 49,.braid 0 0 0,.cycle 16,.cycle
   54,.cancel 0 0,.cycle 9,.cycle 53,.cancel 0 0,.cycle 8,.cycle 52,.cancel 0 0,.cycle 7,.cycle
   51,.cancel 0 0,.cycle 6,.cycle 50,.cancel 0 0,.cycle 5,.cycle 50,.insert 4 .negative,.cycle
   7,.cycle 40,.braid 0 0 0,.cycle 17,.cycle 39,.exposeCycle 1,.cycle 56,.cycle 18,.cycle
   38,.exposeCycle 1,.cycle 56,.cycle 19,.cycle 37,.exposeCycle 1,.cycle 56,.cycle 20,.cycle
   42,.exposeCycle 1,.cycle 56,.cycle 15,.cycle 40,.braid 0 0 0,.cycle 17,.cycle 39,.exposeCycle
   1,.cycle 56,.cycle 18,.cycle 38,.exposeCycle 1,.cycle 56,.cycle 19,.cycle 43,.exposeCycle
   1,.cycle 56,.cycle 14,.cycle 42,.exposeCycle 1,.cycle 56,.cycle 15,.cycle 40,.braid 0 0 0,.cycle
   17,.cycle 39,.exposeCycle 1,.cycle 56,.cycle 18,.cycle 44,.exposeCycle 1,.cycle 56,.cycle
   13,.cycle 43,.exposeCycle 1,.cycle 56,.cycle 14,.cycle 42,.exposeCycle 1,.cycle 56,.cycle
   15,.cycle 40,.braid 0 0 0,.cycle 17,.cycle 45,.cancel 0 0,.cycle 10,.cycle 44,.cancel 0 0,.cycle
   9,.cycle 43,.cancel 0 0,.cycle 8,.cycle 42,.cancel 0 0,.cycle 7,.cycle 41,.cancel 0 0,.cycle
   6,.cycle 41,.insert 4 .negative,.cycle 8,.cycle 31,.braid 0 0 0,.cycle 18,.cycle 30,.exposeCycle
   1,.cycle 48,.cycle 19,.cycle 29,.exposeCycle 1,.cycle 48,.cycle 20,.cycle 28,.exposeCycle
   1,.cycle 48,.cycle 21,.cycle 33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle 31,.braid 0 0 0,.cycle
   18,.cycle 30,.exposeCycle 1,.cycle 48,.cycle 19,.cycle 29,.exposeCycle 1,.cycle 48,.cycle
   20,.cycle 34,.exposeCycle 1,.cycle 48,.cycle 15,.cycle 33,.exposeCycle 1,.cycle 48,.cycle
   16,.cycle 31,.braid 0 0 0,.cycle 18,.cycle 30,.exposeCycle 1,.cycle 48,.cycle 19,.cycle
   35,.exposeCycle 1,.cycle 48,.cycle 14,.cycle 34,.exposeCycle 1,.cycle 48,.cycle 15,.cycle
   33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle 31,.braid 0 0 0,.cycle 18,.cycle 36,.cancel 0
   0,.cycle 11,.cycle 35,.cancel 0 0,.cycle 10,.cycle 34,.cancel 0 0,.cycle 9,.cycle 33,.cancel 0
   0,.cycle 8,.cycle 32,.cancel 0 0,.cycle 7,.cycle 32,.insert 4 .negative,.cycle 9,.cycle
   27,.exposeCycle 1,.cycle 40,.cycle 14,.cycle 26,.exposeCycle 1,.cycle 40,.cycle 15,.cycle
   25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle 28,.exposeCycle 1,.cycle 40,.cycle 13,.cycle
   29,.braid 0 0 0,.cycle 12,.cycle 27,.braid 0 0 0,.cycle 14,.cycle 31,.exposeCycle 1,.cycle
   40,.cycle 10,.cycle 29,.exposeCycle 1,.cycle 40,.cycle 12,.cycle 30,.exposeCycle 1,.cycle
   40,.cycle 11,.cycle 26,.exposeCycle 1,.cycle 40,.cycle 15,.cycle 27,.braid 0 0 0,.cycle
   14,.cycle 29,.exposeCycle 1,.cycle 40,.cycle 12,.cycle 24,.exposeCycle 1,.cycle 40,.cycle
   17,.cycle 23,.exposeCycle 1,.cycle 40,.cycle 18,.cycle 22,.exposeCycle 1,.cycle 40,.cycle
   19,.cycle 25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle 26,.braid 0 0 0,.cycle 15,.cycle
   24,.braid 0 0 0,.cycle 17,.cycle 28,.exposeCycle 1,.cycle 40,.cycle 13,.cycle 26,.exposeCycle
   1,.cycle 40,.cycle 15,.cycle 27,.exposeCycle 1,.cycle 40,.cycle 14,.cycle 23,.exposeCycle
   1,.cycle 40,.cycle 18,.cycle 24,.braid 0 0 0,.cycle 17,.cycle 26,.exposeCycle 1,.cycle 40,.cycle
   15,.cycle 21,.exposeCycle 1,.cycle 40,.cycle 20,.cycle 22,.exposeCycle 1,.cycle 40,.cycle
   19,.cycle 23,.braid 0 0 0,.cycle 18,.cycle 25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle
   20,.exposeCycle 1,.cycle 40,.cycle 21,.cycle 21,.braid 0 0 0,.cycle 20,.cycle 23,.exposeCycle
   1,.cycle 40,.cycle 18,.cycle 24,.exposeCycle 1,.cycle 40,.cycle 17,.cycle 16,.braid 0 0 0,.cycle
   25,.cycle 15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle 18,.exposeCycle 1,.cycle 40,.cycle
   23,.cycle 16,.braid 0 0 0,.cycle 25,.cycle 19,.cancel 0 0,.cycle 20,.cycle 18,.cancel 0 0,.cycle
   19,.cycle 18,.insert 3 .negative,.cycle 21,.cycle 19,.insert 4 .negative,.cycle 22,.cycle
   14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle 13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle
   12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle 15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle
   14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle 16,.exposeCycle 1,.cycle 40,.cycle 25,.cycle
   17,.braid 0 0 0,.cycle 24,.cycle 15,.braid 0 0 0,.cycle 26,.cycle 13,.braid 0 0 0,.cycle
   28,.cycle 11,.braid 0 0 0,.cycle 30,.cycle 13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle
   15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle 17,.exposeCycle 1,.cycle 40,.cycle 24,.cycle
   16,.exposeCycle 1,.cycle 40,.cycle 25,.cycle 14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle
   15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle 10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle
   11,.braid 0 0 0,.cycle 30,.cycle 13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle 14,.exposeCycle
   1,.cycle 40,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle 10,.exposeCycle
   1,.cycle 40,.cycle 31,.cycle 11,.braid 0 0 0,.cycle 30,.cycle 13,.exposeCycle 1,.cycle 40,.cycle
   28,.cycle 8,.exposeCycle 1,.cycle 40,.cycle 33,.cycle 9,.exposeCycle 1,.cycle 40,.cycle
   32,.cycle 10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle 11,.braid 0 0 0,.cycle 30,.cycle
   7,.exposeCycle 1,.cycle 40,.cycle 34,.cycle 6,.exposeCycle 1,.cycle 40,.cycle 35,.cycle
   8,.exposeCycle 1,.cycle 40,.cycle 33,.cycle 9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle
   10,.braid 0 0 0,.cycle 31,.cycle 7,.exposeCycle 1,.cycle 40,.cycle 34,.cycle 8,.braid 0 0
   0,.cycle 33,.cycle 10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle 5,.exposeCycle 1,.cycle
   40,.cycle 36,.cycle 6,.exposeCycle 1,.cycle 40,.cycle 35,.cycle 7,.exposeCycle 1,.cycle
   40,.cycle 34,.cycle 8,.braid 0 0 0,.cycle 33,.cycle 4,.cancel 0 0,.cycle 35,.cycle 3,.cancel 0
   0,.cycle 34,.cycle 2,.cancel 0 0,.cycle 33,.cycle 1,.cancel 0 0,.cycle 32,.cancel 0 0,.cycle
   3,.cycle 4], .trim 30 true, .fixed 4 [.cycle 3,.cycle 26,.cancel 0 0,.cycle 2,.cycle 25,.cancel
   0 0,.cycle 1,.cycle 24,.cancel 0 0,.cycle 24,.insert 3 .positive,.cycle 2,.cycle 25,.insert 2
   .positive,.cycle 3,.cycle 26,.insert 1 .positive,.cycle 4,.cycle 27,.insert 0 .positive,.cycle
   5,.cycle 28,.cycle 27,.braid 0 0 0,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle
   29,.exposeCycle 1,.cycle 31,.cycle 3,.cycle 27,.braid 0 0 0,.cycle 5,.cycle 25,.braid 0 0
   0,.cycle 7,.cycle 30,.exposeCycle 1,.cycle 31,.cycle 2,.cycle 29,.exposeCycle 1,.cycle 31,.cycle
   3,.cycle 27,.exposeCycle 1,.cycle 31,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle
   24,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 22,.exposeCycle
   1,.cycle 31,.cycle 10,.cycle 21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 26,.exposeCycle
   1,.cycle 31,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 31,.cycle
   9,.cycle 27,.exposeCycle 1,.cycle 31,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle
   24,.braid 0 0 0,.cycle 8,.cycle 22,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle
   31,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.insert 3 .positive,.cycle 10,.cycle 25,.insert 2
   .positive,.cycle 11,.cycle 26,.insert 1 .positive,.cycle 12,.cycle 23,.exposeCycle 1,.cycle
   37,.cycle 15,.cycle 24,.exposeCycle 1,.cycle 37,.cycle 14,.cycle 22,.exposeCycle 1,.cycle
   37,.cycle 16,.cycle 20,.braid 0 0 0,.cycle 18,.cycle 22,.braid 0 0 0,.cycle 16,.cycle 24,.braid
   0 0 0,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 37,.cycle 15,.cycle 21,.exposeCycle 1,.cycle
   37,.cycle 17,.cycle 22,.exposeCycle 1,.cycle 37,.cycle 16,.cycle 23,.insert 3 .positive,.cycle
   17,.cycle 24,.insert 2 .positive,.cycle 18,.cycle 25,.insert 1 .positive,.cycle 19,.cycle
   22,.exposeCycle 1,.cycle 43,.cycle 22,.cycle 23,.exposeCycle 1,.cycle 43,.cycle 21,.cycle
   21,.exposeCycle 1,.cycle 43,.cycle 23,.cycle 19,.braid 0 0 0,.cycle 25,.cycle 21,.braid 0 0
   0,.cycle 23,.cycle 23,.braid 0 0 0,.cycle 21,.cycle 22,.exposeCycle 1,.cycle 43,.cycle 22,.cycle
   20,.exposeCycle 1,.cycle 43,.cycle 24,.cycle 21,.exposeCycle 1,.cycle 43,.cycle 23,.cycle
   22,.insert 3 .positive,.cycle 24,.cycle 23,.insert 2 .positive,.cycle 25,.cycle 24,.insert 1
   .positive,.cycle 26,.cycle 21,.exposeCycle 1,.cycle 49,.cycle 29,.cycle 22,.exposeCycle 1,.cycle
   49,.cycle 28,.cycle 20,.exposeCycle 1,.cycle 49,.cycle 30,.cycle 18,.braid 0 0 0,.cycle
   32,.cycle 20,.braid 0 0 0,.cycle 30,.cycle 22,.braid 0 0 0,.cycle 28,.cycle 21,.exposeCycle
   1,.cycle 49,.cycle 29,.cycle 19,.exposeCycle 1,.cycle 49,.cycle 31,.cycle 20,.exposeCycle
   1,.cycle 49,.cycle 30,.cycle 16,.exposeCycle 1,.cycle 49,.cycle 34,.cycle 15,.exposeCycle
   1,.cycle 49,.cycle 35,.cycle 17,.braid 0 0 0,.cycle 33,.cycle 19,.exposeCycle 1,.cycle 49,.cycle
   31,.cycle 16,.exposeCycle 1,.cycle 49,.cycle 34,.cycle 17,.braid 0 0 0,.cycle 33,.cycle
   14,.exposeCycle 1,.cycle 49,.cycle 36,.cycle 15,.braid 0 0 0,.cycle 35,.cycle 17,.exposeCycle
   1,.cycle 49,.cycle 33,.cycle 13,.exposeCycle 1,.cycle 49,.cycle 37,.cycle 12,.exposeCycle
   1,.cycle 49,.cycle 38,.cycle 14,.braid 0 0 0,.cycle 36,.cycle 16,.exposeCycle 1,.cycle 49,.cycle
   34,.cycle 13,.exposeCycle 1,.cycle 49,.cycle 37,.cycle 14,.braid 0 0 0,.cycle 36,.cycle
   11,.exposeCycle 1,.cycle 49,.cycle 39,.cycle 12,.braid 0 0 0,.cycle 38,.cycle 14,.exposeCycle
   1,.cycle 49,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 49,.cycle 40,.cycle 11,.braid 0 0 0,.cycle
   39,.cycle 13,.exposeCycle 1,.cycle 49,.cycle 37,.cycle 9,.exposeCycle 1,.cycle 49,.cycle
   41,.cycle 10,.exposeCycle 1,.cycle 49,.cycle 40,.cycle 11,.braid 0 0 0,.cycle 39,.cycle
   8,.cancel 0 0,.cycle 40,.cycle 7,.cancel 0 0,.cycle 39,.cycle 6,.cancel 0 0,.cycle 38,.cycle
   7,.insert 1 .positive,.cycle 39,.cycle 8,.insert 0 .positive,.cycle 40,.cycle 6,.braid 0 0
   0,.cycle 42,.cycle 3,.cancel 0 0,.cycle 43,.cycle 2,.cancel 0 0,.cycle 42,.cycle 1,.cancel 0
   0,.cycle 41,.cancel 0 0,.cycle 40,.insert 3 .positive,.cycle 2,.cycle 41,.insert 2
   .positive,.cycle 3,.cycle 42,.insert 1 .positive,.cycle 4,.cycle 43,.insert 0 .positive,.cycle
   5,.cycle 44,.cycle 43,.cancel 0 0,.cycle 3,.cycle 42,.cancel 0 0,.cycle 2,.cycle 44,.insert 2
   .positive,.cycle 2,.cycle 45,.insert 1 .positive,.cycle 3,.cycle 46,.insert 0 .positive,.cycle
   4,.cycle 43,.exposeCycle 1,.cycle 49,.cycle 7,.cycle 44,.braid 0 0 0,.cycle 6,.cycle 42,.braid 0
   0 0,.cycle 8,.cycle 44,.exposeCycle 1,.cycle 49,.cycle 6,.cycle 40,.cancel 0 0,.cycle 8,.cycle
   39,.cancel 0 0,.cycle 7,.cycle 41,.insert 1 .positive,.cycle 7,.cycle 39,.braid 0 0 0,.cycle
   9,.cycle 35,.cancel 0 0,.cycle 11,.cycle 34,.cancel 0 0,.cycle 10,.cycle 33,.cancel 0 0,.cycle
   9,.cycle 28,.cancel 0 0,.cycle 12,.cycle 27,.cancel 0 0,.cycle 11,.cycle 26,.cancel 0 0,.cycle
   10,.cycle 21,.cancel 0 0,.cycle 13,.cycle 20,.cancel 0 0,.cycle 12,.cycle 19,.cancel 0 0,.cycle
   11,.cycle 14,.braid 0 0 0,.cycle 16,.cycle 13,.exposeCycle 1,.cycle 29,.cycle 17,.cycle
   16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle 14,.braid 0 0 0,.cycle 16,.cycle 12,.braid 0 0
   0,.cycle 18,.cycle 17,.exposeCycle 1,.cycle 29,.cycle 13,.cycle 16,.exposeCycle 1,.cycle
   29,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 15,.exposeCycle 1,.cycle
   29,.cycle 15,.cycle 11,.braid 0 0 0,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 29,.cycle
   20,.cycle 13,.exposeCycle 1,.cycle 29,.cycle 17,.cycle 11,.braid 0 0 0,.cycle 19,.cycle 9,.braid
   0 0 0,.cycle 21,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 13,.exposeCycle 1,.cycle
   29,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 12,.exposeCycle 1,.cycle
   29,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 29,.cycle 20,.cycle
   11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 7,.exposeCycle 1,.cycle 29,.cycle 23,.cycle
   8,.braid 0 0 0,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 29,.cycle 20,.cycle 6,.exposeCycle
   1,.cycle 29,.cycle 24,.cycle 5,.exposeCycle 1,.cycle 29,.cycle 25,.cycle 7,.braid 0 0 0,.cycle
   23,.cycle 9,.exposeCycle 1,.cycle 29,.cycle 21,.cycle 6,.exposeCycle 1,.cycle 29,.cycle
   24,.cycle 7,.braid 0 0 0,.cycle 23,.cycle 4,.exposeCycle 1,.cycle 29,.cycle 26,.cycle 5,.braid 0
   0 0,.cycle 25,.cycle 7,.exposeCycle 1,.cycle 29,.cycle 23,.cycle 3,.cancel 0 0,.cycle 25,.cycle
   2,.cancel 0 0,.cycle 24,.cycle 1,.cancel 0 0,.cycle 23,.cancel 0 0], .fixed 4 [.cycle 2,.cancel
   0 0,.cycle 18], .fixed 4 [.cycle 2,.cycle 1,.braid 0 0 0,.cycle 19], .fixed 4 [.cycle 3,.braid 0
   0 0,.cycle 2,.cancel 0 0,.cycle 16], .fixed 4 [.cycle 4,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle
   14], .fixed 4 [.cycle 1,.exposeCycle 1,.cycle 15,.cycle 1,.braid 0 0 0,.cycle 15,.cycle
   3,.cancel 0 0,.cycle 11,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12], .fixed 4 [.cycle 13,.braid
   0 0 0,.cycle 2,.cancel 0 0,.cycle 10]]

private def replay37 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11], .flype 0 2 10 false, .fixed 5 [.cycle 13, .cycle 10,.cycle 2,.insert 4
   .negative,.cycle 13, .cycle 3,.cycle 2,.insert 4 .negative,.cycle 15, .cycle 3,.cancel 0 0,
   .cycle 2,.cycle 2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle 6,.cycle 2,.insert 3
   .positive,.cycle 17,.braid 0 0 0, .cycle 18,.cycle 2,.insert 1 .positive,.cycle 19,.braid 0 0 0,
   .cycle 20,.cancel 0 0, .cycle 16,.cycle 2,.cancel 0 0,.cycle 15], .flype 14 3 4 true, .fixed 5
   [.cycle 2,.insert 0 .positive,.cycle 17,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle
   1,.exposeCycle 1,.cycle 16, .cycle 1,.insert 1 .negative, .cycle 17,.exposeCycle 1,.cycle 18,
   .cycle 1,.insert 1 .negative, .cycle 21,.insert 0 .negative,.cycle 2,.cycle 22,.insert 1
   .negative,.cycle 3,.cycle 23,.insert 2 .negative,.cycle 4,.cycle 24,.insert 3 .negative,.cycle
   5,.cycle 25,.insert 4 .negative,.cycle 6,.cycle 26,.cycle 25,.exposeCycle 1,.cycle 30,.cycle
   6,.cycle 26,.braid 0 0 0,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 30,.cycle 3,.cycle
   29,.exposeCycle 1,.cycle 30,.cycle 2,.cycle 22,.braid 0 0 0,.cycle 9,.cycle 24,.cancel 0
   0,.cycle 5,.cycle 23,.cancel 0 0,.cycle 4,.cycle 23,.insert 1 .negative,.cycle 6,.cycle
   24,.insert 2 .negative,.cycle 7,.cycle 25,.insert 3 .negative,.cycle 8,.cycle 26,.insert 4
   .negative,.cycle 9,.cycle 21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle 20,.exposeCycle 1,.cycle
   34,.cycle 15,.cycle 22,.exposeCycle 1,.cycle 34,.cycle 13,.cycle 23,.exposeCycle 1,.cycle
   34,.cycle 12,.cycle 24,.braid 0 0 0,.cycle 11,.cycle 21,.exposeCycle 1,.cycle 34,.cycle
   14,.cycle 22,.braid 0 0 0,.cycle 13,.cycle 24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle
   19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle
   21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle 22,.braid 0 0 0,.cycle 13,.cycle 18,.exposeCycle
   1,.cycle 34,.cycle 17,.cycle 17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 19,.exposeCycle
   1,.cycle 34,.cycle 16,.cycle 20,.exposeCycle 1,.cycle 34,.cycle 15,.cycle 21,.braid 0 0 0,.cycle
   14,.cycle 18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle 19,.braid 0 0 0,.cycle 16,.cycle
   21,.exposeCycle 1,.cycle 34,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle
   17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 18,.exposeCycle 1,.cycle 34,.cycle 17,.cycle
   19,.braid 0 0 0,.cycle 16,.cycle 15,.exposeCycle 1,.cycle 34,.cycle 20,.cycle 16,.exposeCycle
   1,.cycle 34,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 18,.braid 0 0 0,.cycle
   17,.cycle 14,.exposeCycle 1,.cycle 34,.cycle 21,.cycle 13,.exposeCycle 1,.cycle 34,.cycle
   22,.cycle 12,.exposeCycle 1,.cycle 34,.cycle 23,.cycle 15,.exposeCycle 1,.cycle 34,.cycle
   20,.cycle 16,.braid 0 0 0,.cycle 19,.cycle 14,.braid 0 0 0,.cycle 21,.cycle 18,.exposeCycle
   1,.cycle 34,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 17,.exposeCycle
   1,.cycle 34,.cycle 18,.cycle 13,.exposeCycle 1,.cycle 34,.cycle 22,.cycle 14,.braid 0 0 0,.cycle
   21,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 9,.braid 0 0 0,.cycle 26,.cycle
   11,.cancel 0 0,.cycle 22,.cycle 10,.cancel 0 0,.cycle 21,.cycle 10,.insert 1 .negative,.cycle
   23,.cycle 11,.insert 2 .negative,.cycle 24,.cycle 12,.insert 3 .negative,.cycle 25,.cycle
   13,.insert 4 .negative,.cycle 26,.cycle 6,.braid 0 0 0,.cycle 33,.cycle 8,.cancel 0 0,.cycle
   29,.cycle 7,.cancel 0 0,.cycle 28,.cycle 7,.insert 1 .negative,.cycle 30,.cycle 8,.insert 2
   .negative,.cycle 31,.cycle 9,.insert 3 .negative,.cycle 32,.cycle 10,.insert 4 .negative,.cycle
   33,.cycle 5,.braid 0 0 0,.cycle 38,.cycle 7,.exposeCycle 1,.cycle 42,.cycle 36,.cycle
   8,.exposeCycle 1,.cycle 42,.cycle 35,.cycle 9,.exposeCycle 1,.cycle 42,.cycle 34,.cycle
   4,.cancel 0 0,.cycle 37,.cycle 3,.cancel 0 0,.cycle 36,.cycle 2,.cancel 0 0,.cycle 35,.cycle
   1,.cancel 0 0,.cycle 34,.cancel 0 0,.cycle 1], .trim 32 true, .fixed 4 [.cycle 32,.insert 3
   .positive,.cycle 2,.cycle 33,.insert 2 .positive,.cycle 3,.cycle 34,.insert 1 .positive,.cycle
   4,.cycle 35,.insert 0 .positive,.cycle 5,.cycle 36,.cycle 35,.exposeCycle 1,.cycle 39,.cycle
   5,.cycle 36,.exposeCycle 1,.cycle 39,.cycle 4,.cycle 37,.braid 0 0 0,.cycle 3,.cycle 34,.cancel
   0 0,.cycle 4,.cycle 33,.cancel 0 0,.cycle 3,.cycle 32,.cancel 0 0,.cycle 2,.cycle 27,.braid 0 0
   0,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle 29,.exposeCycle 1,.cycle 33,.cycle
   5,.cycle 27,.braid 0 0 0,.cycle 7,.cycle 25,.braid 0 0 0,.cycle 9,.cycle 30,.exposeCycle
   1,.cycle 33,.cycle 4,.cycle 29,.exposeCycle 1,.cycle 33,.cycle 5,.cycle 27,.exposeCycle 1,.cycle
   33,.cycle 7,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle
   24,.braid 0 0 0,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 12,.cycle 27,.exposeCycle 1,.cycle
   33,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle 24,.exposeCycle 1,.cycle
   33,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle 21,.braid 0 0 0,.cycle 13,.cycle
   23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle
   20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 33,.cycle 15,.cycle
   21,.braid 0 0 0,.cycle 13,.cycle 23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 20,.exposeCycle
   1,.cycle 33,.cycle 14,.cycle 21,.braid 0 0 0,.cycle 13,.cycle 18,.exposeCycle 1,.cycle 33,.cycle
   16,.cycle 19,.braid 0 0 0,.cycle 15,.cycle 21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle
   17,.cancel 0 0,.cycle 15,.cycle 16,.cancel 0 0,.cycle 14,.cycle 15,.cancel 0 0,.cycle 13,.cycle
   10,.cancel 0 0,.cycle 16,.cycle 9,.cancel 0 0,.cycle 15,.cycle 8,.cancel 0 0,.cycle 14,.cycle
   3,.cancel 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 16,.cycle 1,.cancel 0 0,.cycle 15,.cancel 0
   0], .fixed 4 [.cycle 5,.cycle 1,.braid 0 0 0,.cycle 13], .fixed 4 [.cycle 3,.braid 0 0 0,.cycle
   2,.cancel 0 0,.cycle 10]]

private def replay38 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11], .flype 0 2 10 false, .fixed 5 [.cycle 13, .cycle 10,.cycle 2,.insert 4
   .negative,.cycle 13, .cycle 3,.cycle 2,.insert 4 .negative,.cycle 15, .cycle 3,.cancel 0 0,
   .cycle 2,.cycle 2,.insert 1 .positive,.cycle 15,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle
   2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 4,.insert 1 .positive,.cycle 15,.cycle 5,.insert 0
   .positive,.cycle 16,.cycle 3,.braid 0 0 0,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle
   3,.exposeCycle 1,.cycle 20,.cycle 18,.exposeCycle 1,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 20,
   .cycle 9,.cycle 2,.insert 3 .negative,.cycle 21, .cycle 22,.exposeCycle 1,.cycle 22,.cycle
   1,.insert 2 .negative,.cycle 24,.cycle 2,.insert 3 .negative,.cycle 25, .cycle 24,.braid 0 0
   0,.cycle 2,.exposeCycle 1,.cycle 26,.cycle 25,.cycle 1,.exposeCycle 1,.cycle 26,.cycle
   26,.exposeCycle 1,.cycle 26,.cycle 3,.exposeCycle 1,.cycle 26,.cycle 24,.cycle 4,.exposeCycle
   1,.cycle 26,.cycle 23,.cycle 6,.insert 1 .positive,.cycle 23,.cycle 7,.insert 0 .positive,.cycle
   24,.cycle 5,.braid 0 0 0,.cycle 26,.cycle 4,.exposeCycle 1,.cycle 30,.cycle 27,.cycle
   5,.exposeCycle 1,.cycle 30,.cycle 26,.cycle 2,.braid 0 0 0,.cycle 29,.cycle 4,.exposeCycle
   1,.cycle 30,.cycle 27,.cycle 1,.exposeCycle 1,.cycle 30,.cycle 30,.cycle 2,.braid 0 0 0,.cycle
   29, .cycle 31,.insert 0 .negative,.cycle 2,.cycle 32,.insert 1 .negative,.cycle 3,.cycle
   33,.insert 2 .negative,.cycle 4,.cycle 34,.insert 3 .negative,.cycle 5,.cycle 35,.insert 4
   .negative,.cycle 6,.cycle 36,.cycle 32,.braid 0 0 0,.cycle 9,.cycle 31,.exposeCycle 1,.cycle
   40,.cycle 10,.cycle 34,.exposeCycle 1,.cycle 40,.cycle 7,.cycle 32,.braid 0 0 0,.cycle 9,.cycle
   35,.cancel 0 0,.cycle 4,.cycle 34,.cancel 0 0,.cycle 3,.cycle 33,.cancel 0 0,.cycle 2,.cycle
   33,.insert 2 .negative,.cycle 4,.cycle 34,.insert 3 .negative,.cycle 5,.cycle 35,.insert 4
   .negative,.cycle 6,.cycle 30,.cancel 0 0,.cycle 9,.cycle 30,.insert 0 .negative,.cycle 11,.cycle
   31,.insert 1 .negative,.cycle 12,.cycle 32,.insert 2 .negative,.cycle 13,.cycle 33,.insert 3
   .negative,.cycle 14,.cycle 34,.insert 4 .negative,.cycle 15,.cycle 29,.cancel 0 0,.cycle
   18,.cycle 29,.insert 0 .negative,.cycle 20,.cycle 30,.insert 1 .negative,.cycle 21,.cycle
   31,.insert 2 .negative,.cycle 22,.cycle 32,.insert 3 .negative,.cycle 23,.cycle 33,.insert 4
   .negative,.cycle 24,.cycle 28,.cancel 0 0,.cycle 27,.cycle 28,.insert 0 .negative,.cycle
   29,.cycle 29,.insert 1 .negative,.cycle 30,.cycle 30,.insert 2 .negative,.cycle 31,.cycle
   31,.insert 3 .negative,.cycle 32,.cycle 32,.insert 4 .negative,.cycle 33,.cycle 27,.exposeCycle
   1,.cycle 64,.cycle 38,.cycle 26,.exposeCycle 1,.cycle 64,.cycle 39,.cycle 28,.exposeCycle
   1,.cycle 64,.cycle 37,.cycle 29,.exposeCycle 1,.cycle 64,.cycle 36,.cycle 30,.braid 0 0 0,.cycle
   35,.cycle 27,.exposeCycle 1,.cycle 64,.cycle 38,.cycle 28,.braid 0 0 0,.cycle 37,.cycle
   30,.exposeCycle 1,.cycle 64,.cycle 35,.cycle 25,.exposeCycle 1,.cycle 64,.cycle 40,.cycle
   26,.exposeCycle 1,.cycle 64,.cycle 39,.cycle 27,.exposeCycle 1,.cycle 64,.cycle 38,.cycle
   28,.braid 0 0 0,.cycle 37,.cycle 24,.exposeCycle 1,.cycle 64,.cycle 41,.cycle 23,.exposeCycle
   1,.cycle 64,.cycle 42,.cycle 25,.exposeCycle 1,.cycle 64,.cycle 40,.cycle 26,.exposeCycle
   1,.cycle 64,.cycle 39,.cycle 27,.braid 0 0 0,.cycle 38,.cycle 24,.exposeCycle 1,.cycle 64,.cycle
   41,.cycle 25,.braid 0 0 0,.cycle 40,.cycle 27,.exposeCycle 1,.cycle 64,.cycle 38,.cycle
   22,.exposeCycle 1,.cycle 64,.cycle 43,.cycle 23,.exposeCycle 1,.cycle 64,.cycle 42,.cycle
   24,.exposeCycle 1,.cycle 64,.cycle 41,.cycle 25,.braid 0 0 0,.cycle 40,.cycle 21,.exposeCycle
   1,.cycle 64,.cycle 44,.cycle 22,.exposeCycle 1,.cycle 64,.cycle 43,.cycle 23,.exposeCycle
   1,.cycle 64,.cycle 42,.cycle 24,.braid 0 0 0,.cycle 41,.cycle 20,.exposeCycle 1,.cycle 64,.cycle
   45,.cycle 21,.exposeCycle 1,.cycle 64,.cycle 44,.cycle 22,.braid 0 0 0,.cycle 43,.cycle
   24,.exposeCycle 1,.cycle 64,.cycle 41,.cycle 19,.exposeCycle 1,.cycle 64,.cycle 46,.cycle
   18,.exposeCycle 1,.cycle 64,.cycle 47,.cycle 20,.exposeCycle 1,.cycle 64,.cycle 45,.cycle
   21,.braid 0 0 0,.cycle 44,.cycle 19,.braid 0 0 0,.cycle 46,.cycle 17,.braid 0 0 0,.cycle
   48,.cycle 19,.exposeCycle 1,.cycle 64,.cycle 46,.cycle 21,.exposeCycle 1,.cycle 64,.cycle
   44,.cycle 23,.exposeCycle 1,.cycle 64,.cycle 42,.cycle 22,.exposeCycle 1,.cycle 64,.cycle
   43,.cycle 20,.exposeCycle 1,.cycle 64,.cycle 45,.cycle 21,.exposeCycle 1,.cycle 64,.cycle
   44,.cycle 16,.exposeCycle 1,.cycle 64,.cycle 49,.cycle 17,.braid 0 0 0,.cycle 48,.cycle
   19,.exposeCycle 1,.cycle 64,.cycle 46,.cycle 20,.exposeCycle 1,.cycle 64,.cycle 45,.cycle
   15,.exposeCycle 1,.cycle 64,.cycle 50,.cycle 16,.exposeCycle 1,.cycle 64,.cycle 49,.cycle
   17,.braid 0 0 0,.cycle 48,.cycle 19,.exposeCycle 1,.cycle 64,.cycle 46,.cycle 12,.braid 0 0
   0,.cycle 53,.cycle 14,.cancel 0 0,.cycle 49,.cycle 14,.insert 2 .negative,.cycle 51,.cycle
   15,.insert 3 .negative,.cycle 52,.cycle 16,.insert 4 .negative,.cycle 53,.cycle 7,.braid 0 0
   0,.cycle 62,.cycle 6,.exposeCycle 1,.cycle 68,.cycle 63,.cycle 5,.exposeCycle 1,.cycle 68,.cycle
   64,.cycle 9,.exposeCycle 1,.cycle 68,.cycle 60,.cycle 7,.braid 0 0 0,.cycle 62,.cycle
   6,.exposeCycle 1,.cycle 68,.cycle 63,.cycle 10,.exposeCycle 1,.cycle 68,.cycle 59,.cycle
   9,.exposeCycle 1,.cycle 68,.cycle 60,.cycle 7,.braid 0 0 0,.cycle 62,.cycle 11,.cancel 0
   0,.cycle 56,.cycle 10,.cancel 0 0,.cycle 55,.cycle 9,.cancel 0 0,.cycle 54,.cycle 9,.insert 4
   .negative,.cycle 56,.cycle 4,.cancel 0 0,.cycle 59,.cycle 3,.cancel 0 0,.cycle 58,.cycle
   2,.cancel 0 0,.cycle 57,.cycle 1,.cancel 0 0,.cycle 56,.cancel 0 0,.cycle 55,.insert 0
   .negative,.cycle 2,.cycle 56,.insert 1 .negative,.cycle 3,.cycle 57,.insert 2 .negative,.cycle
   4,.cycle 58,.insert 3 .negative,.cycle 5,.cycle 59,.insert 4 .negative,.cycle 6,.cycle 60,.cycle
   59,.exposeCycle 1,.cycle 64,.cycle 6,.cycle 58,.exposeCycle 1,.cycle 64,.cycle 7,.cycle
   57,.exposeCycle 1,.cycle 64,.cycle 8,.cycle 60,.exposeCycle 1,.cycle 64,.cycle 5,.cycle
   59,.exposeCycle 1,.cycle 64,.cycle 6,.cycle 61,.exposeCycle 1,.cycle 64,.cycle 4,.cycle
   62,.braid 0 0 0,.cycle 3,.cycle 60,.braid 0 0 0,.cycle 5,.cycle 62,.exposeCycle 1,.cycle
   64,.cycle 3,.cycle 58,.braid 0 0 0,.cycle 7,.cycle 60,.exposeCycle 1,.cycle 64,.cycle 5,.cycle
   61,.exposeCycle 1,.cycle 64,.cycle 4,.cycle 56,.exposeCycle 1,.cycle 64,.cycle 9,.cycle
   57,.exposeCycle 1,.cycle 64,.cycle 8,.cycle 58,.braid 0 0 0,.cycle 7,.cycle 60,.exposeCycle
   1,.cycle 64,.cycle 5,.cycle 55,.exposeCycle 1,.cycle 64,.cycle 10,.cycle 56,.exposeCycle
   1,.cycle 64,.cycle 9,.cycle 57,.exposeCycle 1,.cycle 64,.cycle 8,.cycle 58,.braid 0 0 0,.cycle
   7,.cycle 49,.braid 0 0 0,.cycle 16,.cycle 48,.exposeCycle 1,.cycle 64,.cycle 17,.cycle
   47,.exposeCycle 1,.cycle 64,.cycle 18,.cycle 46,.exposeCycle 1,.cycle 64,.cycle 19,.cycle
   51,.exposeCycle 1,.cycle 64,.cycle 14,.cycle 49,.braid 0 0 0,.cycle 16,.cycle 48,.exposeCycle
   1,.cycle 64,.cycle 17,.cycle 47,.exposeCycle 1,.cycle 64,.cycle 18,.cycle 52,.exposeCycle
   1,.cycle 64,.cycle 13,.cycle 51,.exposeCycle 1,.cycle 64,.cycle 14,.cycle 49,.braid 0 0 0,.cycle
   16,.cycle 48,.exposeCycle 1,.cycle 64,.cycle 17,.cycle 53,.exposeCycle 1,.cycle 64,.cycle
   12,.cycle 52,.exposeCycle 1,.cycle 64,.cycle 13,.cycle 51,.exposeCycle 1,.cycle 64,.cycle
   14,.cycle 49,.braid 0 0 0,.cycle 16,.cycle 54,.cancel 0 0,.cycle 9,.cycle 53,.cancel 0 0,.cycle
   8,.cycle 52,.cancel 0 0,.cycle 7,.cycle 51,.cancel 0 0,.cycle 6,.cycle 50,.cancel 0 0,.cycle
   5,.cycle 50,.insert 4 .negative,.cycle 7,.cycle 40,.braid 0 0 0,.cycle 17,.cycle 39,.exposeCycle
   1,.cycle 56,.cycle 18,.cycle 38,.exposeCycle 1,.cycle 56,.cycle 19,.cycle 37,.exposeCycle
   1,.cycle 56,.cycle 20,.cycle 42,.exposeCycle 1,.cycle 56,.cycle 15,.cycle 40,.braid 0 0 0,.cycle
   17,.cycle 39,.exposeCycle 1,.cycle 56,.cycle 18,.cycle 38,.exposeCycle 1,.cycle 56,.cycle
   19,.cycle 43,.exposeCycle 1,.cycle 56,.cycle 14,.cycle 42,.exposeCycle 1,.cycle 56,.cycle
   15,.cycle 40,.braid 0 0 0,.cycle 17,.cycle 39,.exposeCycle 1,.cycle 56,.cycle 18,.cycle
   44,.exposeCycle 1,.cycle 56,.cycle 13,.cycle 43,.exposeCycle 1,.cycle 56,.cycle 14,.cycle
   42,.exposeCycle 1,.cycle 56,.cycle 15,.cycle 40,.braid 0 0 0,.cycle 17,.cycle 45,.cancel 0
   0,.cycle 10,.cycle 44,.cancel 0 0,.cycle 9,.cycle 43,.cancel 0 0,.cycle 8,.cycle 42,.cancel 0
   0,.cycle 7,.cycle 41,.cancel 0 0,.cycle 6,.cycle 41,.insert 4 .negative,.cycle 8,.cycle
   31,.braid 0 0 0,.cycle 18,.cycle 30,.exposeCycle 1,.cycle 48,.cycle 19,.cycle 29,.exposeCycle
   1,.cycle 48,.cycle 20,.cycle 28,.exposeCycle 1,.cycle 48,.cycle 21,.cycle 33,.exposeCycle
   1,.cycle 48,.cycle 16,.cycle 31,.braid 0 0 0,.cycle 18,.cycle 30,.exposeCycle 1,.cycle 48,.cycle
   19,.cycle 29,.exposeCycle 1,.cycle 48,.cycle 20,.cycle 34,.exposeCycle 1,.cycle 48,.cycle
   15,.cycle 33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle 31,.braid 0 0 0,.cycle 18,.cycle
   30,.exposeCycle 1,.cycle 48,.cycle 19,.cycle 35,.exposeCycle 1,.cycle 48,.cycle 14,.cycle
   34,.exposeCycle 1,.cycle 48,.cycle 15,.cycle 33,.exposeCycle 1,.cycle 48,.cycle 16,.cycle
   31,.braid 0 0 0,.cycle 18,.cycle 36,.cancel 0 0,.cycle 11,.cycle 35,.cancel 0 0,.cycle 10,.cycle
   34,.cancel 0 0,.cycle 9,.cycle 33,.cancel 0 0,.cycle 8,.cycle 32,.cancel 0 0,.cycle 7,.cycle
   32,.insert 4 .negative,.cycle 9,.cycle 27,.exposeCycle 1,.cycle 40,.cycle 14,.cycle
   26,.exposeCycle 1,.cycle 40,.cycle 15,.cycle 25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle
   28,.exposeCycle 1,.cycle 40,.cycle 13,.cycle 29,.braid 0 0 0,.cycle 12,.cycle 27,.braid 0 0
   0,.cycle 14,.cycle 31,.exposeCycle 1,.cycle 40,.cycle 10,.cycle 29,.exposeCycle 1,.cycle
   40,.cycle 12,.cycle 30,.exposeCycle 1,.cycle 40,.cycle 11,.cycle 26,.exposeCycle 1,.cycle
   40,.cycle 15,.cycle 27,.braid 0 0 0,.cycle 14,.cycle 29,.exposeCycle 1,.cycle 40,.cycle
   12,.cycle 24,.exposeCycle 1,.cycle 40,.cycle 17,.cycle 23,.exposeCycle 1,.cycle 40,.cycle
   18,.cycle 22,.exposeCycle 1,.cycle 40,.cycle 19,.cycle 25,.exposeCycle 1,.cycle 40,.cycle
   16,.cycle 26,.braid 0 0 0,.cycle 15,.cycle 24,.braid 0 0 0,.cycle 17,.cycle 28,.exposeCycle
   1,.cycle 40,.cycle 13,.cycle 26,.exposeCycle 1,.cycle 40,.cycle 15,.cycle 27,.exposeCycle
   1,.cycle 40,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 40,.cycle 18,.cycle 24,.braid 0 0 0,.cycle
   17,.cycle 26,.exposeCycle 1,.cycle 40,.cycle 15,.cycle 21,.exposeCycle 1,.cycle 40,.cycle
   20,.cycle 22,.exposeCycle 1,.cycle 40,.cycle 19,.cycle 23,.braid 0 0 0,.cycle 18,.cycle
   25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle 20,.exposeCycle 1,.cycle 40,.cycle 21,.cycle
   21,.braid 0 0 0,.cycle 20,.cycle 23,.exposeCycle 1,.cycle 40,.cycle 18,.cycle 24,.exposeCycle
   1,.cycle 40,.cycle 17,.cycle 16,.braid 0 0 0,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 40,.cycle
   26,.cycle 18,.exposeCycle 1,.cycle 40,.cycle 23,.cycle 16,.braid 0 0 0,.cycle 25,.cycle
   19,.cancel 0 0,.cycle 20,.cycle 18,.cancel 0 0,.cycle 19,.cycle 18,.insert 3 .negative,.cycle
   21,.cycle 19,.insert 4 .negative,.cycle 22,.cycle 14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle
   13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle 12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle
   15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle 14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle
   16,.exposeCycle 1,.cycle 40,.cycle 25,.cycle 17,.braid 0 0 0,.cycle 24,.cycle 15,.braid 0 0
   0,.cycle 26,.cycle 13,.braid 0 0 0,.cycle 28,.cycle 11,.braid 0 0 0,.cycle 30,.cycle
   13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle 15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle
   17,.exposeCycle 1,.cycle 40,.cycle 24,.cycle 16,.exposeCycle 1,.cycle 40,.cycle 25,.cycle
   14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle 15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle
   10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle 11,.braid 0 0 0,.cycle 30,.cycle 13,.exposeCycle
   1,.cycle 40,.cycle 28,.cycle 14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle 9,.exposeCycle
   1,.cycle 40,.cycle 32,.cycle 10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle 11,.braid 0 0 0,.cycle
   30,.cycle 13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle 8,.exposeCycle 1,.cycle 40,.cycle
   33,.cycle 9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle 10,.exposeCycle 1,.cycle 40,.cycle
   31,.cycle 11,.braid 0 0 0,.cycle 30,.cycle 7,.exposeCycle 1,.cycle 40,.cycle 34,.cycle
   6,.exposeCycle 1,.cycle 40,.cycle 35,.cycle 8,.exposeCycle 1,.cycle 40,.cycle 33,.cycle
   9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle 10,.braid 0 0 0,.cycle 31,.cycle 7,.exposeCycle
   1,.cycle 40,.cycle 34,.cycle 8,.braid 0 0 0,.cycle 33,.cycle 10,.exposeCycle 1,.cycle 40,.cycle
   31,.cycle 5,.exposeCycle 1,.cycle 40,.cycle 36,.cycle 6,.exposeCycle 1,.cycle 40,.cycle
   35,.cycle 7,.exposeCycle 1,.cycle 40,.cycle 34,.cycle 8,.braid 0 0 0,.cycle 33,.cycle 4,.cancel
   0 0,.cycle 35,.cycle 3,.cancel 0 0,.cycle 34,.cycle 2,.cancel 0 0,.cycle 33,.cycle 1,.cancel 0
   0,.cycle 32,.cancel 0 0,.cycle 3,.cycle 4], .trim 30 true, .fixed 4 [.cycle 3,.cycle 26,.cancel
   0 0,.cycle 2,.cycle 25,.cancel 0 0,.cycle 1,.cycle 24,.cancel 0 0,.cycle 24,.insert 3
   .positive,.cycle 2,.cycle 25,.insert 2 .positive,.cycle 3,.cycle 26,.insert 1 .positive,.cycle
   4,.cycle 27,.insert 0 .positive,.cycle 5,.cycle 28,.cycle 27,.braid 0 0 0,.cycle 5,.cycle
   26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 29,.exposeCycle 1,.cycle 31,.cycle 3,.cycle
   27,.braid 0 0 0,.cycle 5,.cycle 25,.braid 0 0 0,.cycle 7,.cycle 30,.exposeCycle 1,.cycle
   31,.cycle 2,.cycle 29,.exposeCycle 1,.cycle 31,.cycle 3,.cycle 27,.exposeCycle 1,.cycle
   31,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 24,.braid 0 0 0,.cycle 8,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle
   21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle
   24,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 27,.exposeCycle
   1,.cycle 31,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 24,.braid 0 0 0,.cycle
   8,.cycle 22,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 20,.braid
   0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 23,.exposeCycle 1,.cycle
   31,.cycle 9,.cycle 24,.insert 3 .positive,.cycle 10,.cycle 25,.insert 2 .positive,.cycle
   11,.cycle 26,.insert 1 .positive,.cycle 12,.cycle 23,.exposeCycle 1,.cycle 37,.cycle 15,.cycle
   24,.exposeCycle 1,.cycle 37,.cycle 14,.cycle 22,.exposeCycle 1,.cycle 37,.cycle 16,.cycle
   20,.braid 0 0 0,.cycle 18,.cycle 22,.braid 0 0 0,.cycle 16,.cycle 24,.braid 0 0 0,.cycle
   14,.cycle 23,.exposeCycle 1,.cycle 37,.cycle 15,.cycle 21,.exposeCycle 1,.cycle 37,.cycle
   17,.cycle 22,.exposeCycle 1,.cycle 37,.cycle 16,.cycle 23,.insert 3 .positive,.cycle 17,.cycle
   24,.insert 2 .positive,.cycle 18,.cycle 25,.insert 1 .positive,.cycle 19,.cycle 22,.exposeCycle
   1,.cycle 43,.cycle 22,.cycle 23,.exposeCycle 1,.cycle 43,.cycle 21,.cycle 21,.exposeCycle
   1,.cycle 43,.cycle 23,.cycle 19,.braid 0 0 0,.cycle 25,.cycle 21,.braid 0 0 0,.cycle 23,.cycle
   23,.braid 0 0 0,.cycle 21,.cycle 22,.exposeCycle 1,.cycle 43,.cycle 22,.cycle 20,.exposeCycle
   1,.cycle 43,.cycle 24,.cycle 21,.exposeCycle 1,.cycle 43,.cycle 23,.cycle 22,.insert 3
   .positive,.cycle 24,.cycle 23,.insert 2 .positive,.cycle 25,.cycle 24,.insert 1 .positive,.cycle
   26,.cycle 21,.exposeCycle 1,.cycle 49,.cycle 29,.cycle 22,.exposeCycle 1,.cycle 49,.cycle
   28,.cycle 20,.exposeCycle 1,.cycle 49,.cycle 30,.cycle 18,.braid 0 0 0,.cycle 32,.cycle
   20,.braid 0 0 0,.cycle 30,.cycle 22,.braid 0 0 0,.cycle 28,.cycle 21,.exposeCycle 1,.cycle
   49,.cycle 29,.cycle 19,.exposeCycle 1,.cycle 49,.cycle 31,.cycle 20,.exposeCycle 1,.cycle
   49,.cycle 30,.cycle 16,.exposeCycle 1,.cycle 49,.cycle 34,.cycle 15,.exposeCycle 1,.cycle
   49,.cycle 35,.cycle 17,.braid 0 0 0,.cycle 33,.cycle 19,.exposeCycle 1,.cycle 49,.cycle
   31,.cycle 16,.exposeCycle 1,.cycle 49,.cycle 34,.cycle 17,.braid 0 0 0,.cycle 33,.cycle
   14,.exposeCycle 1,.cycle 49,.cycle 36,.cycle 15,.braid 0 0 0,.cycle 35,.cycle 17,.exposeCycle
   1,.cycle 49,.cycle 33,.cycle 13,.exposeCycle 1,.cycle 49,.cycle 37,.cycle 12,.exposeCycle
   1,.cycle 49,.cycle 38,.cycle 14,.braid 0 0 0,.cycle 36,.cycle 16,.exposeCycle 1,.cycle 49,.cycle
   34,.cycle 13,.exposeCycle 1,.cycle 49,.cycle 37,.cycle 14,.braid 0 0 0,.cycle 36,.cycle
   11,.exposeCycle 1,.cycle 49,.cycle 39,.cycle 12,.braid 0 0 0,.cycle 38,.cycle 14,.exposeCycle
   1,.cycle 49,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 49,.cycle 40,.cycle 11,.braid 0 0 0,.cycle
   39,.cycle 13,.exposeCycle 1,.cycle 49,.cycle 37,.cycle 9,.exposeCycle 1,.cycle 49,.cycle
   41,.cycle 10,.exposeCycle 1,.cycle 49,.cycle 40,.cycle 11,.braid 0 0 0,.cycle 39,.cycle
   8,.cancel 0 0,.cycle 40,.cycle 7,.cancel 0 0,.cycle 39,.cycle 6,.cancel 0 0,.cycle 38,.cycle
   7,.insert 1 .positive,.cycle 39,.cycle 8,.insert 0 .positive,.cycle 40,.cycle 6,.braid 0 0
   0,.cycle 42,.cycle 3,.cancel 0 0,.cycle 43,.cycle 2,.cancel 0 0,.cycle 42,.cycle 1,.cancel 0
   0,.cycle 41,.cancel 0 0,.cycle 40,.insert 3 .positive,.cycle 2,.cycle 41,.insert 2
   .positive,.cycle 3,.cycle 42,.insert 1 .positive,.cycle 4,.cycle 43,.insert 0 .positive,.cycle
   5,.cycle 44,.cycle 43,.cancel 0 0,.cycle 3,.cycle 42,.cancel 0 0,.cycle 2,.cycle 44,.insert 2
   .positive,.cycle 2,.cycle 45,.insert 1 .positive,.cycle 3,.cycle 46,.insert 0 .positive,.cycle
   4,.cycle 43,.exposeCycle 1,.cycle 49,.cycle 7,.cycle 44,.braid 0 0 0,.cycle 6,.cycle 42,.braid 0
   0 0,.cycle 8,.cycle 44,.exposeCycle 1,.cycle 49,.cycle 6,.cycle 40,.cancel 0 0,.cycle 8,.cycle
   39,.cancel 0 0,.cycle 7,.cycle 41,.insert 1 .positive,.cycle 7,.cycle 39,.braid 0 0 0,.cycle
   9,.cycle 35,.cancel 0 0,.cycle 11,.cycle 34,.cancel 0 0,.cycle 10,.cycle 33,.cancel 0 0,.cycle
   9,.cycle 28,.cancel 0 0,.cycle 12,.cycle 27,.cancel 0 0,.cycle 11,.cycle 26,.cancel 0 0,.cycle
   10,.cycle 21,.cancel 0 0,.cycle 13,.cycle 20,.cancel 0 0,.cycle 12,.cycle 19,.cancel 0 0,.cycle
   11,.cycle 14,.braid 0 0 0,.cycle 16,.cycle 13,.exposeCycle 1,.cycle 29,.cycle 17,.cycle
   16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle 14,.braid 0 0 0,.cycle 16,.cycle 12,.braid 0 0
   0,.cycle 18,.cycle 17,.exposeCycle 1,.cycle 29,.cycle 13,.cycle 16,.exposeCycle 1,.cycle
   29,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 15,.exposeCycle 1,.cycle
   29,.cycle 15,.cycle 11,.braid 0 0 0,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 29,.cycle
   20,.cycle 13,.exposeCycle 1,.cycle 29,.cycle 17,.cycle 11,.braid 0 0 0,.cycle 19,.cycle 9,.braid
   0 0 0,.cycle 21,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 13,.exposeCycle 1,.cycle
   29,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 12,.exposeCycle 1,.cycle
   29,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 29,.cycle 20,.cycle
   11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 7,.exposeCycle 1,.cycle 29,.cycle 23,.cycle
   8,.braid 0 0 0,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 29,.cycle 20,.cycle 6,.exposeCycle
   1,.cycle 29,.cycle 24,.cycle 5,.exposeCycle 1,.cycle 29,.cycle 25,.cycle 7,.braid 0 0 0,.cycle
   23,.cycle 9,.exposeCycle 1,.cycle 29,.cycle 21,.cycle 6,.exposeCycle 1,.cycle 29,.cycle
   24,.cycle 7,.braid 0 0 0,.cycle 23,.cycle 4,.exposeCycle 1,.cycle 29,.cycle 26,.cycle 5,.braid 0
   0 0,.cycle 25,.cycle 7,.exposeCycle 1,.cycle 29,.cycle 23,.cycle 3,.cancel 0 0,.cycle 25,.cycle
   2,.cancel 0 0,.cycle 24,.cycle 1,.cancel 0 0,.cycle 23,.cancel 0 0], .fixed 4 [.cycle 2,.cancel
   0 0,.cycle 18], .fixed 4 [.cycle 2,.cycle 1,.braid 0 0 0,.cycle 19], .fixed 4 [.cycle 3,.braid 0
   0 0,.cycle 2,.cancel 0 0,.cycle 16], .fixed 4 [.cycle 4,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle
   14], .fixed 4 [.cycle 1,.exposeCycle 1,.cycle 15,.cycle 1,.braid 0 0 0,.cycle 15,.cycle
   3,.cancel 0 0,.cycle 11,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12], .fixed 4 [.cycle 13,.braid
   0 0 0,.cycle 2,.cancel 0 0,.cycle 10]]

private def replay39 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .braid 2 2 2, .cycle 2, .exposeCycle 4,
   .cycle 2, .braid 0 2 3, .cycle 11, .braid 1 1 1], .trim 1 false]

def replayTables32233_0 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 4, 4, 3, 3, 2, 1, 4, 3, 2], [([p 0,p 0,m 1,m 0,p 4,p 4,m 3,m 3,m 2,p 1,p 4,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,p 4,p 4,m 3,m 3,m 2,m 1,p 4,m 3,p 2], replay1),
     ([p 0,p 0,m 1,m 0,p 4,p 4,m 3,m 3,p 2,p 1,p 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,p 0,p 4,p 4,m 3,m 3,m 2,p 1,p 4,m 3,m 2], replay1),
     ([p 0,p 0,p 1,m 0,p 4,p 4,m 3,m 3,p 2,m 1,p 4,m 3,m 2], replay2),
     ([p 0,p 0,p 1,p 0,p 4,p 4,m 3,m 3,m 2,m 1,p 4,m 3,m 2], replay0)]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 4, 4, 3, 2], [([p 0,p 0,p 1,p 0,p 3,m 4,p 3,m 2,p 1,m 4,m 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 2,p 1,m 4,m 4,m 3,m 2], replay0),
     ([p 0,p 0,p 1,m 0,p 3,m 4,p 3,m 2,m 1,m 4,m 4,m 3,m 2], replay3)]),
   ([0, 0, 1, 0, 3, 4, 4, 3, 2, 1, 3, 2, 4], [([p 0,p 0,p 1,m 0,p 3,m 4,m 4,m 3,p 2,p 1,m 3,m 2,m 4], replay4)]),
   ([0, 0, 1, 0, 4, 3, 3, 2, 1, 4, 3, 2, 4], [([p 0,p 0,m 1,m 0,p 4,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4], replay5),
     ([p 0,p 0,p 1,p 0,m 4,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 3,p 2,m 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 3,m 2,m 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 3,m 2,m 1,p 4,m 3,p 2,p 4], replay7),
     ([p 0,p 0,p 1,m 0,m 4,m 3,m 3,m 2,m 1,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4], replay5),
     ([p 0,p 0,p 1,p 0,m 4,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,m 4,p 3,p 3,m 2,p 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 3,m 2,p 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 3,m 2,p 1,p 4,m 3,m 2,p 4], replay7),
     ([p 0,p 0,m 1,p 0,m 4,m 3,m 3,m 2,p 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 3,p 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 3,p 2,m 1,p 4,m 3,m 2,p 4], replay8),
     ([p 0,p 0,p 1,m 0,m 4,m 3,m 3,p 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,m 4,p 3,p 3,m 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 3,m 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 3,m 2,m 1,p 4,m 3,m 2,p 4], replay5),
     ([p 0,p 0,p 1,p 0,m 4,m 3,m 3,m 2,m 1,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 3,p 2,p 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,p 2,p 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 3,m 2,p 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 3,p 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,p 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 3,m 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,m 2,m 1,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 3,p 2,p 1,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 3,p 2,m 1,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,p 2,m 1,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,m 2,m 1,m 4,p 3,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 3, 3, 2, 1, 4, 3, 2, 4, 4], [([p 0,p 0,m 1,m 0,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4,p 4], replay9),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 2,m 1,p 4,m 3,p 2,p 4,p 4], replay10),
     ([p 0,p 0,m 1,m 0,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4,p 4], replay9),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 2,p 1,p 4,m 3,m 2,p 4,p 4], replay10),
     ([p 0,p 0,p 1,m 0,m 3,m 3,p 2,m 1,p 4,m 3,m 2,p 4,p 4], replay11),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 2,m 1,p 4,m 3,m 2,p 4,p 4], replay9)]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 4, 4, 3, 3, 2], [([p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 1,p 4,p 4,m 3,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 2,m 1,p 4,p 4,m 3,m 3,p 2], replay10),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,p 4,p 4,m 3,m 3,m 2], replay0),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 2,p 1,p 4,p 4,m 3,m 3,m 2], replay10),
     ([p 0,p 0,p 1,m 0,p 4,m 3,p 2,m 1,p 4,p 4,m 3,m 3,m 2], replay11),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 2,m 1,p 4,p 4,m 3,m 3,m 2], replay0)])]

def replayCodes32233_0 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 4, 4, 3, 3, 2, 1, 4, 3, 2], [18216603720503, 18218961668073, 21354817738343, 21355032095893, 21357175685913, 21357390043463]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 4, 4, 3, 2], [21396791463433, 21396791464885, 21397005823645]),
   ([0, 0, 1, 0, 3, 4, 4, 3, 2, 1, 3, 2, 4], [33311974154174]),
   ([0, 0, 1, 0, 4, 3, 3, 2, 1, 4, 3, 2, 4], [29901910265063, 29901910278252, 29901910279704, 29902103218802, 29902122705973, 29902124623823, 29902124638464, 30187202448503, 30187202461692, 30187202463144, 30187220017582, 30187220017703, 30187221934343, 30187221948984, 30187414889413, 30187416807263, 30187416821904, 30187434376463, 30187434376584, 30187436293103, 30187436307744, 33016739677582, 33016739677703, 33016759163543, 33016954036463, 33016954036584, 33016973522303, 33016973523755, 33302051346983, 33302265705743, 33302265707195, 33302285194366]),
   ([0, 0, 1, 0, 3, 3, 2, 1, 4, 3, 2, 4, 4], [30964210860023, 30964230347073, 30990146513063, 30990148283293, 30990166000113, 30990167770343]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 4, 4, 3, 3, 2], [18205355918663, 18205375405713, 21343782523823, 21343784294053, 21343802010873, 21343803781103])]

def replayTables32233_1 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 4, 4, 3, 2, 1, 3, 4, 3, 2], [([p 0,p 0,p 1,m 0,m 4,m 4,m 3,p 2,p 1,m 3,m 4,p 3,m 2], replay12)]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 3, 2, 4], [([p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,p 2,p 4], replay5),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 2,m 1,p 4,m 3,m 3,p 2,p 4], replay10),
     ([p 0,p 0,p 1,m 0,m 4,p 3,p 2,p 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 2,p 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,m 4,p 3,m 2,p 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,m 4,p 3,p 2,m 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 2,m 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,p 1,p 0,m 4,p 3,m 2,m 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 1,m 4,m 3,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,p 4,m 3,m 3,m 2,p 4], replay5),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,m 2,p 4], replay10),
     ([p 0,p 0,p 1,m 0,p 4,m 3,p 2,m 1,p 4,m 3,m 3,m 2,p 4], replay11),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 2,m 1,p 4,m 3,m 3,m 2,p 4], replay5),
     ([p 0,p 0,m 1,p 0,m 4,p 3,p 2,p 1,m 4,m 3,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,p 0,m 4,p 3,p 2,m 1,m 4,m 3,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,p 2,m 1,m 4,m 3,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 1,m 4,m 3,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,m 1,p 4,p 3,p 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 2,m 1,p 4,p 3,p 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,p 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 2,m 1,p 4,m 3,m 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 2,p 1,p 4,p 3,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 1,p 4,p 3,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,m 1,p 4,p 3,p 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 2,m 1,p 4,p 3,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 2,m 1,p 4,p 3,p 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,p 0,p 4,m 3,p 2,p 1,p 4,m 3,m 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,p 4,m 3,m 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,p 2,m 1,p 4,m 3,m 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 2,m 1,p 4,m 3,m 3,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 4, 3, 3, 2, 4], [([p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,p 4,m 3,m 3,p 2,p 4], replay5),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,p 4,m 3,m 3,p 2,p 4], replay13),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,p 4,m 3,m 3,m 2,p 4], replay5),
     ([p 0,p 0,m 1,p 0,m 3,m 2,p 1,p 4,p 4,m 3,m 3,m 2,p 4], replay13),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,p 4,p 4,m 3,m 3,m 2,p 4], replay14),
     ([p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,p 4,m 3,m 3,m 2,p 4], replay5)]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 3, 4, 3, 2, 4], [([p 0,p 0,p 1,m 0,m 4,p 3,m 2,p 1,p 3,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,m 2,p 1,p 3,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,m 4,p 3,m 2,m 1,p 3,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 1,p 3,p 4,m 3,p 2,p 4], replay6),
     ([p 0,p 0,m 1,p 0,m 4,p 3,m 2,p 1,p 3,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,p 0,m 4,p 3,m 2,m 1,p 3,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 1,p 3,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,p 0,m 4,m 3,p 2,p 1,m 3,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,m 4,m 3,p 2,p 1,m 3,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,p 1,m 0,m 4,m 3,p 2,m 1,m 3,p 4,m 3,m 2,p 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,m 1,m 3,m 4,p 3,p 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,p 1,m 0,m 4,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4], replay15),
     ([p 0,p 0,p 1,m 0,p 4,m 3,p 2,m 1,m 3,m 4,p 3,m 2,m 4], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,m 1,m 3,m 4,p 3,m 2,m 4], replay6)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 3, 2, 4, 4], [([p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,m 3,p 2,p 4,p 4], replay9),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,m 3,p 2,p 4,p 4], replay13),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,m 3,m 3,m 2,p 4,p 4], replay9),
     ([p 0,p 0,m 1,p 0,m 3,m 2,p 1,p 4,m 3,m 3,m 2,p 4,p 4], replay13),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,p 4,m 3,m 3,m 2,p 4,p 4], replay14),
     ([p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,m 3,m 3,m 2,p 4,p 4], replay9)]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 2, 4, 4], [([p 0,p 0,p 1,m 0,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 4], replay14)])]

def replayCodes32233_1 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 4, 4, 3, 2, 1, 3, 4, 3, 2], [21106746227084]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 3, 2, 4], [29900776466023, 29900795953073, 29900988906812, 29900988906933, 29900990677163, 29901008393983, 29901008394104, 29901010164213, 29901010165665, 30186086365073, 30186088135303, 30186105852123, 30186107622353, 30186300576213, 30186320063263, 30186320064715, 30186321836276, 33010927186062, 33010928957623, 33039204841292, 33039204842744, 33039224329794, 33296221140942, 33296221141063, 33296238856673, 33296240628113, 33296240628234, 33324514740342, 33324514741794, 33324516512024, 33324534228844, 33324535999074]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 4, 3, 3, 2, 4], [29900887737623, 29900889509063, 30186199247183, 30186199406903, 30186201018623, 30186201178343]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 3, 4, 3, 2, 4], [29902705549421, 29902705549542, 29902725036592, 29902725036713, 30188017218822, 30188036705872, 30188036707324, 30188229967072, 30188229968524, 30188249455574, 33017786670254, 33303078853573, 33303078853694, 33303078868214, 33303098340744, 33303098340865]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 3, 2, 4, 4], [30964107787383, 30964109558823, 30990045050933, 30990045210653, 30990046822373, 30990046982093]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 2, 4, 4], [34411836381044])]

def replayTables32233_2 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 4, 4, 3], [([p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,p 2,p 4,p 4,m 3], replay16),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,p 2,p 4,p 4,m 3], replay13),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,m 3,m 2,p 4,p 4,m 3], replay16),
     ([p 0,p 0,m 1,p 0,m 3,m 2,p 1,p 4,m 3,m 2,p 4,p 4,m 3], replay13),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,p 4,m 3,m 2,p 4,p 4,m 3], replay14),
     ([p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,m 3,m 2,p 4,p 4,m 3], replay16)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 4, 3, 2, 3, 4], []),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 3, 4, 4], [([p 0,p 0,p 1,m 0,p 3,m 2,p 1,m 4,m 3,p 2,m 3,m 4,m 4], replay17)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 4, 3, 2, 3], [([p 0,p 0,p 1,m 0,m 2,p 1,m 4,p 3,m 4,m 4,m 3,p 2,m 3], replay18)]),
   ([0, 0, 1, 0, 2, 1, 4, 4, 3, 3, 2, 4, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,p 4,p 4,m 3,m 3,p 2,p 4,m 3], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,p 4,m 3,m 3,p 2,p 4,m 3], replay19),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,p 4,m 3,m 3,m 2,p 4,m 3], replay9),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,p 4,m 3,m 3,m 2,p 4,m 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,p 4,m 3,m 3,m 2,p 4,m 3], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,p 4,m 3,m 3,m 2,p 4,m 3], replay9)]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 4, 3, 2, 4, 3], [([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 4,m 4,p 3,p 2,m 4,p 3], replay9),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,m 4,p 3,p 2,m 4,p 3], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,m 4,p 3,p 2,m 4,p 3], replay19),
     ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,m 4,m 4,p 3,m 2,m 4,p 3], replay9),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 4,m 4,p 3,m 2,m 4,p 3], replay9),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 4,m 4,p 3,m 2,m 4,p 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 4,m 4,p 3,m 2,m 4,p 3], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 4,m 4,p 3,m 2,m 4,p 3], replay9),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 4,m 4,p 3,p 2,m 4,m 3], replay21),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,m 4,m 4,p 3,m 2,m 4,m 3], replay9),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 4,m 4,p 3,m 2,m 4,m 3], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 4,m 4,p 3,m 2,m 4,m 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 4,m 4,p 3,m 2,m 4,m 3], replay20)])]

def replayCodes32233_2 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 4, 4, 3], [27922355265993, 27922357037433, 27924713052633, 27924713212353, 27924714824073, 27924714983793]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 4, 3, 2, 3, 4], []),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 3, 4, 4], [34458605737854]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 4, 3, 2, 3], [26767362529194]),
   ([0, 0, 1, 0, 2, 1, 4, 4, 3, 3, 2, 4, 3], [27825689527593, 27825689688523, 27851626937553, 27851626950863, 27851627098483, 27851627111793]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 4, 3, 2, 4, 3], [24970661305712, 24970661307164, 24970661468094, 24996598715672, 24996598717124, 24996598730434, 24996598878054, 24996598891364, 28109089683764, 28135025335473, 28135025336925, 28135025497855, 28135027093724])]

def replayTables32233_3 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 4, 3, 3, 2, 4, 4, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,m 3,p 2,p 4,p 4,m 3], replay16),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,m 3,p 2,p 4,p 4,m 3], replay19),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 3,m 2,p 4,p 4,m 3], replay16),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 3,m 2,p 4,p 4,m 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 3,m 2,p 4,p 4,m 3], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 3,m 2,p 4,p 4,m 3], replay16)]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 4, 3], [([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,m 4,p 3], replay16),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,m 4,p 3], replay16),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,p 3,p 2,m 4,m 4,p 3], replay19),
     ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 4,p 3], replay16),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 4,p 3], replay16),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 4,p 3,m 2,m 4,m 4,p 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 4,p 3,m 2,m 4,m 4,p 3], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 4,p 3,m 2,m 4,m 4,p 3], replay16),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,m 4,m 3], replay22),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,m 4,p 3,m 2,m 4,m 4,m 3], replay16),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 4,p 3,m 2,m 4,m 4,m 3], replay16),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 4,p 3,m 2,m 4,m 4,m 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 4,m 3], replay20)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 3, 4], [([p 0,p 0,p 1,m 0,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,m 4,m 3,p 2,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,m 4,m 3,p 2,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,m 4,m 3,p 2,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,p 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 4,m 3,p 4,m 3,p 2,m 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 4,m 3,p 2,m 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 4,m 3,p 2,m 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3,m 4], replay24)]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 4, 3, 2, 3, 4], [([p 0,p 0,p 1,m 0,p 2,p 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay25),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay9),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay25),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay25),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay9),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay9),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 4,m 4,p 3,m 2,p 3,p 4], replay9),
     ([p 0,p 0,m 1,p 0,p 2,m 1,m 3,m 4,m 4,p 3,m 2,p 3,p 4], replay25),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 4,p 4,m 3,p 2,m 3,p 4], replay9),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 4,p 4,m 3,p 2,m 3,p 4], replay9),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,m 4,m 4,m 3,p 2,m 3,p 4], replay9),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 4,m 4,m 3,p 2,m 3,p 4], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 4,m 4,m 3,p 2,m 3,p 4], replay19),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,m 4,m 3,p 2,m 3,p 4], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,m 4,m 3,p 2,m 3,p 4], replay19),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 3,m 4,m 4,p 3,m 2,p 3,m 4], replay25),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 3,m 4,m 4,p 3,m 2,p 3,m 4], replay9),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 4,m 4,p 3,m 2,p 3,m 4], replay9),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 4,m 4,p 3,m 2,p 3,m 4], replay9),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 4,p 4,m 3,p 2,m 3,m 4], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 4,p 4,m 3,p 2,m 3,m 4], replay25),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 4,p 4,m 3,p 2,m 3,m 4], replay25),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 4,p 4,m 3,p 2,m 3,m 4], replay9),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 4,p 4,m 3,p 2,m 3,m 4], replay9),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 4,p 4,m 3,p 2,m 3,m 4], replay25),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 4,p 4,m 3,p 2,m 3,m 4], replay9),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 4,m 4,m 3,p 2,m 3,m 4], replay26),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 4,m 4,m 3,p 2,m 3,m 4], replay9)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 3, 2, 4, 3, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,p 3,p 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,p 3,p 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,m 3,p 2,p 4,m 3,p 4], replay16),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,m 3,p 2,p 4,m 3,p 4], replay19),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 4,m 3,m 3,p 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,m 3,m 3,p 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,m 3,m 3,p 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 4,p 3,p 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,p 3,p 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,p 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,p 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,p 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 3,m 2,p 4,m 3,p 4], replay16),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 3,m 2,p 4,m 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 3,m 2,p 4,m 3,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 3,m 2,p 4,m 3,p 4], replay16),
     ([p 0,p 0,p 1,p 0,p 2,p 1,m 4,m 3,m 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 4,m 3,m 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 4,m 3,m 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 4,m 3,m 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 4,m 3,m 3,m 2,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,p 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 3,p 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,p 0,p 2,p 1,p 4,m 3,m 3,m 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,p 2,m 1,p 4,m 3,m 3,m 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,m 3,m 2,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 3,m 2,m 4,p 3,m 4], replay23)]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 2, 4, 4, 3, 4], [([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 3,p 2,p 4,p 4,m 3,p 4], replay27),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 3,p 2,p 4,p 4,m 3,p 4], replay19),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 3,m 2,p 4,p 4,m 3,p 4], replay27),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 3,m 2,p 4,p 4,m 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 3,m 2,p 4,p 4,m 3,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 3,m 2,p 4,p 4,m 3,p 4], replay27)])]

def replayCodes32233_3 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 4, 3, 3, 2, 4, 4, 3], [27922345895753, 27922346056683, 27924703828803, 27924703842113, 27924703989733, 27924704003043]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 4, 3], [25094989456692, 25094989458144, 25094989619074, 25097347389742, 25097347391194, 25097347404504, 25097347552124, 25097347565434, 28233417834744, 28235774009543, 28235774010995, 28235774171925, 28235775767794]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 3, 4], [30679197748563, 30679197748684, 30679197895094, 30679197909614, 30679197909735, 33555697273671, 33555697273792, 33555697287102, 33555697434722, 33555697434843, 33555697448032, 33555697449484, 33817429480682, 33817429482134, 33817429643064, 33817626125284]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 4, 3, 2, 3, 4], [30417518687051, 30417518687172, 30417518700482, 30417518848102, 30417518848223, 30417518861412, 30417518862864, 30417520618453, 30679017195872, 30679017210513, 30679250894062, 30679250895514, 30679251056444, 30679252667075, 30679252828005, 33555948834123, 33555948995053, 33555948996505, 33555949011146, 33817445426183, 33817445587113, 33817447197623, 33817447197744, 33817447344154, 33817447358674, 33817447358795, 33817679272114, 33817681042344]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 3, 2, 4, 3, 4], [30775230673782, 30775230688423, 30775462601863, 30775462762793, 30775464371972, 30775464373424, 30775464534354, 30777588474942, 30777588475063, 30777588621473, 30777588635993, 30777588636114, 30777820534913, 30777820548223, 30777820695843, 30777820709153, 30777822305022, 30777822306474, 30777822319784, 30777822467404, 30777822480714, 33654516717812, 33654516717933, 33654516731243, 33654516878863, 33654516878984, 33654516892173, 33654516893625, 33656874664293, 33656874825223, 33656874826675, 33656874841316]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 2, 4, 4, 3, 4], [30784249544423, 30784249705353, 30784463888663, 30784463901973, 30784464049593, 30784464062903])]

def replayTables32233_4 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 4, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 4,m 3,p 2,m 3,p 4,p 4], replay28),
     ([p 0,p 0,p 1,m 0,p 2,p 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,p 0,p 2,m 1,m 3,p 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 3,m 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 3,m 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 4,p 3,m 2,p 3,m 4,m 4], replay28),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,p 4,m 3,p 2,m 3,m 4,m 4], replay16),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 4,m 3,p 2,m 3,m 4,m 4], replay16),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 4,m 3,p 2,m 3,m 4,m 4], replay19),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 4,m 3,p 2,m 3,m 4,m 4], replay16),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 4,m 3,p 2,m 3,m 4,m 4], replay19),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 4,m 3,p 2,m 3,m 4,m 4], replay29),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 4,m 3,p 2,m 3,m 4,m 4], replay16)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 4, 3, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,p 4,p 4,m 3,m 3], replay27),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 2,p 4,p 4,m 3,m 3], replay19),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 2,p 4,p 4,m 3,m 3], replay27),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 2,p 4,p 4,m 3,m 3], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,p 4,m 3,m 3], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,p 4,m 3,m 3], replay27)]),
   ([0, 0, 1, 0, 2, 1, 4, 4, 3, 2, 3, 4, 3], [([p 0,p 0,p 1,m 0,m 2,p 1,m 4,m 4,m 3,p 2,m 3,m 4,p 3], replay30)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 4, 4, 3], [([p 0,p 0,p 1,m 0,m 2,p 1,m 4,m 3,p 2,m 3,m 4,m 4,p 3], replay31)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 3, 4], [([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3,p 4], replay27),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 2,p 4,m 3,m 3,p 4], replay19),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,p 4], replay27),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3,p 4], replay27),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 4,p 3,m 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 4,p 3,m 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,m 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,m 2,m 4,m 3,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,p 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,p 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 4,m 3,m 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,m 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,m 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 2,p 4,p 3,p 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3,m 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3,m 4], replay23)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 4, 3, 3, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,m 4,m 4,p 3,p 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 2,m 4,m 4,p 3,p 3,p 4], replay33),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 2,m 4,m 4,p 3,p 3,p 4], replay19),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,m 4,m 4,p 3,p 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,m 4,m 4,p 3,p 3,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,m 4,m 4,p 3,p 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,p 4,p 4,m 3,m 3,p 4], replay19),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,p 4,p 4,m 3,m 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,p 4,p 4,m 3,m 3,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,p 4,p 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,p 2,m 4,m 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 2,m 4,m 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,m 4,m 4,m 3,m 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 2,m 4,m 4,m 3,m 3,p 4], replay34),
     ([p 0,p 0,p 1,p 0,p 2,p 1,p 3,m 2,m 4,m 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,m 2,m 4,m 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,m 2,m 4,m 4,m 3,m 3,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 2,m 4,m 4,m 3,m 3,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,m 2,m 4,m 4,m 3,m 3,p 4], replay32),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 2,m 4,m 4,m 3,m 3,p 4], replay20),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,m 4,m 4,p 3,p 3,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,m 4,m 4,p 3,p 3,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 2,m 4,m 4,p 3,p 3,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,m 4,m 4,p 3,p 3,m 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,m 1,p 3,p 2,p 4,p 4,m 3,m 3,m 4], replay35),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay20),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay20),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay32),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,p 4,p 4,m 3,m 3,m 4], replay32),
     ([p 0,p 0,m 1,p 0,p 2,m 1,p 3,m 2,p 4,p 4,m 3,m 3,m 4], replay36),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 3,m 2,p 4,p 4,m 3,m 3,m 4], replay19),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 3,m 2,p 4,p 4,m 3,m 3,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 2,p 4,p 4,m 3,m 3,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 4,p 4,m 3,m 3,m 4], replay32)])]

def replayCodes32233_4 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 4, 4], [31034852938332, 31034852952973, 31034872279093, 31034872440023, 31034874050533, 31034874050654, 31034874197064, 31034874211584, 31034874211705, 34434798988701, 34434798988822, 34434799002132, 34434799149752, 34434799149873, 34434799163062, 34434799164514, 34434800920103, 34434820246223, 34434820407153, 34434820408605, 34434820423246, 34458592837802, 34458592839254, 34458593000184, 34458594610815, 34458594771745, 34458612326304, 34458614096534]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 4, 3, 3], [27645822939263, 27645823100193, 27646037283503, 27646037296813, 27646037444433, 27646037457743]),
   ([0, 0, 1, 0, 2, 1, 4, 4, 3, 2, 3, 4, 3], [25043332510824]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 4, 4, 3], [25101599152114]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 3, 4], [30758313891383, 30758314052313, 30758528235623, 30758528248933, 30758528396553, 30758528409863, 30760654108702, 30760654108823, 30760654122133, 30760654269753, 30760654269874, 30760654283063, 30760654284515, 30760868466373, 30760868627303, 30760868628755, 30760868643396, 33585493319302, 33585493333943, 33585707531652, 33585707531773, 33585707678183, 33585707692703, 33585707692824, 33896742266652, 33896742268104, 33896742429034, 33896956610892, 33896956612344, 33896956625654, 33896956773274, 33896956786584]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 4, 3, 3, 4], [30450432680042, 30450432694683, 30450434305193, 30450434466123, 30450452020682, 30450452020803, 30450452167213, 30450452181733, 30450452181854, 30450453777723, 30450453791033, 30450453938653, 30450453951963, 30759109468682, 30759109483323, 30759111093833, 30759111254763, 30759128955853, 30759128970494, 30759130566363, 30759130579673, 30759130727293, 30759130740603, 30761681627392, 30761681628844, 30761681789774, 30761683400284, 30761701099922, 30761701101374, 30761701114684, 30761701262304, 30761701275614, 30761702872814, 33588862828324, 33588862842965, 33588882315495, 33588882330136, 33897537858713, 33897539455792, 33897539455913, 33897539469223, 33897539616843, 33897539616964, 33897539630153, 33897539631605, 33897557331243, 33897558941753, 33897559102683, 33897559104135, 33897559118776])]

def replayTables32233_5 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 4, 3, 4], [([p 0,p 0,p 1,m 0,p 2,p 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,m 2,p 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 4,m 3,p 2,m 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,m 3,p 2,m 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,m 3,p 2,m 3,p 4,m 3,p 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 4,m 3,p 2,m 3,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,m 3,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,p 2,m 3,m 4,p 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 2,m 3,m 4,p 3,m 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,p 2,m 3,m 4,p 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 4,m 3,p 2,m 3,m 4,p 3,m 4], replay31)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 3, 4, 4, 3, 4], [([p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 2,m 3,m 4,m 4,p 3,m 4], replay34)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 4, 4], [([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,p 4,m 3,m 3,p 4,p 4], replay19),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,p 4,m 3,m 3,p 4,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,m 3,p 4,p 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,p 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,m 1,p 3,p 2,m 4,m 3,m 3,p 4,p 4], replay37),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay20),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay20),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,p 0,p 2,m 1,p 3,m 2,m 4,m 3,m 3,p 4,p 4], replay38),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 3,m 2,m 4,m 3,m 3,p 4,p 4], replay19),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 3,m 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,m 4,m 3,m 3,p 4,p 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,p 4,p 3,p 3,m 4,m 4], replay19),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 2,p 4,p 3,p 3,m 4,m 4], replay39),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 2,p 4,p 3,p 3,m 4,m 4], replay19),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,p 4,p 3,p 3,m 4,m 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,p 4,p 3,p 3,m 4,m 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,p 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,m 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,m 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 2,m 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,m 4,p 3,p 3,m 4,m 4], replay32),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,p 2,p 4,m 3,m 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 2,p 4,m 3,m 3,m 4,m 4], replay32),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,p 4,m 3,m 3,m 4,m 4], replay19),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 2,p 4,m 3,m 3,m 4,m 4], replay34),
     ([p 0,p 0,p 1,p 0,p 2,p 1,p 3,m 2,p 4,m 3,m 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,m 2,p 4,m 3,m 3,m 4,m 4], replay32),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,m 2,p 4,m 3,m 3,m 4,m 4], replay19),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 2,p 4,m 3,m 3,m 4,m 4], replay20),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,m 2,p 4,m 3,m 3,m 4,m 4], replay32),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 2,p 4,m 3,m 3,m 4,m 4], replay20)])]

def replayCodes32233_5 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 4, 3, 4], [30779732049111, 30779732049232, 30779732062542, 30779732210162, 30779732210283, 30779732223472, 30779732224924, 30781895138402, 30781895139854, 30781895300784, 33660947498883, 33660947499004, 33660947645414, 33660947659934, 33660947660055, 33660949270444]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 3, 4, 4, 3, 4], [33666246237834]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 4, 4], [31042063191602, 31042063206243, 31042064816753, 31042064977683, 31042082678773, 31042082693414, 31042084289283, 31042084302593, 31042084450213, 31042084463523, 31042277563793, 31042279160872, 31042279160993, 31042279174303, 31042279321923, 31042279322044, 31042279335233, 31042279336685, 31042297036323, 31042298646833, 31042298807763, 31042298809215, 31042298823856, 34437507866642, 34437507881283, 34437509491793, 34437509652723, 34437527207282, 34437527207403, 34437527353813, 34437527368333, 34437527368454, 34437528964323, 34437528977633, 34437529125253, 34437529138563, 34437723997084, 34437724011725, 34437743484255, 34437743498896, 34465803091072, 34465803092524, 34465803253454, 34465804863964, 34465822563602, 34465822565054, 34465822578364, 34465822725984, 34465822739294, 34465824336494])]

end Jones.ThirteenCrossing.HintedProfiles
