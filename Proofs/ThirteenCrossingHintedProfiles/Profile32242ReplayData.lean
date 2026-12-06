import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def replay0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 4, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid
   0 0 0, .cycle 7, .braid 0 0 4, .cycle 11, .braid 0 0 0, .cycle 8, .cancel 0 4]]

private def replay2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.braid 4 4 4, .cycle 3, .exposeCycle 4], .flype 11 2 11 false, .fixed 5 [.cycle 11,
   .braid 0 0 0, .cycle 2, .cancel 0 4]]

private def replay3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12,
   .cancel 0 0]]

private def replay4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 0 0 4, .cycle 11, .braid 0 0 0, .cycle 8,
   .cancel 0 4]]

private def replay5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 3 3 3, .cycle 2, .braid 1 1 1], .flype 3 2 8 false, .fixed 5 [.cycle
   8, .braid 0 0 3, .cycle 2, .cancel 0 3]]

private def replay6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .exposeCycle 4], .flype 0 2 3 true,
   .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1
   true]

private def replay7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 1, .braid 0 0
   0, .cycle 2, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10, .exposeCycle 3, .cycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 10,
   .exposeCycle 2, .exposeCycle 2, .braid 1 1 5], .trim 1 false]

private def replay9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 0 0 4, .cycle 10, .braid 0 0 1, .cycle 9,
   .cancel 0 3]]

private def replay10 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 0 0 0, .cycle 6, .braid 0 0 4, .cycle 9, .braid 1 1 2, .cycle 4,
   .braid 0 0 5, .cycle 11, .braid 1 1 1], .trim 1 false]

private def replay11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .braid 4 4 4], .flype 3 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2,
   .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11, .braid 0 0 4, .cycle 1, .braid 0 0 4, .cycle 9, .braid 0 0 1, .cycle 1,
   .braid 0 0 1, .cycle 2, .braid 1 1 6], .trim 1 false]

private def replay13 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]

private def replay14 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle
   2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay15 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 1, .braid 0 0 0, .cycle 2,
   .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay16 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .braid 4 4 4, .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle
   12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay17 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 9, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 10,
   .braid 0 0 1, .cycle 11, .braid 1 1 1], .flype 10 2 6 true, .fixed 5 [.cycle 5, .exposeCycle 2,
   .cycle 1, .braid 0 0 4, .cycle 5, .braid 1 1 1, .cycle 10, .cancel 0 2]]

private def replay18 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle
   12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay19 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle
   2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay20 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4], .flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1,
   .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def replay21 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 12,
   .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def replay22 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 12, .cancel 0 4]]

private def replay23 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]

private def replay24 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]

private def replay25 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 6, .cycle 5, .braid 1 1 1, .cycle 8, .exposeCycle 5],
   .flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 6, .braid 1 1 5, .cycle 10, .braid 1 1 1,
   .cycle 2, .braid 1 1 7], .trim 1 true]

private def replay26 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
   0 0 0], .trim 1 true]

private def replay27 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 8, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12,
   .cancel 0 0]]

private def replay28 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .exposeCycle 7, .braid 0 0 0], .flype 2 2 11 false, .fixed 5 [.cycle 11,
   .braid 0 0 0, .cycle 2, .cancel 0 0]]

private def replay29 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0
   8], .trim 1 true]

private def replay30 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10,.exposeCycle 1,.cycle 12, .cycle 1,.insert 3 .negative, .cycle 13,.insert 4
   .negative, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 13], .flype 0 2 3 false,
   .fixed 5 [.cycle 15, .cycle 2,.insert 4 .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle
   9,.exposeCycle 1,.cycle 14, .cycle 1,.exposeCycle 1,.cycle 14, .cycle 1,.exposeCycle 1,.cycle
   14,.cycle 1,.exposeCycle 1,.cycle 14,.cycle 14,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,
   .cycle 12,.cycle 2,.insert 2 .positive,.cycle 15,.braid 0 0 0, .cycle 3,.cycle 2,.insert 2
   .positive,.cycle 17,.braid 0 0 0, .cycle 3,.exposeCycle 1,.cycle 18,.cycle 4,.insert 2
   .positive,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 20,
   .cycle 21,.insert 4 .positive,.cycle 2,.cycle 22,.insert 3 .positive,.cycle 3,.cycle 23,.insert
   2 .positive,.cycle 4,.cycle 24,.insert 1 .positive,.cycle 5,.cycle 25,.insert 0 .positive,.cycle
   6,.cycle 26,.cycle 25,.braid 0 0 0,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle
   27,.exposeCycle 1,.cycle 30,.cycle 4,.cycle 25,.braid 0 0 0,.cycle 6,.cycle 28,.exposeCycle
   1,.cycle 30,.cycle 3,.cycle 27,.exposeCycle 1,.cycle 30,.cycle 4,.cycle 29,.exposeCycle 1,.cycle
   30,.cycle 2,.cycle 28,.exposeCycle 1,.cycle 30,.cycle 3,.cycle 23,.braid 0 0 0,.cycle 8,.cycle
   25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle
   27,.exposeCycle 1,.cycle 30,.cycle 4,.cycle 22,.braid 0 0 0,.cycle 9,.cycle 21,.exposeCycle
   1,.cycle 30,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 22,.braid 0 0 0,.cycle
   9,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle
   26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle
   20,.braid 0 0 0,.cycle 11,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 23,.exposeCycle
   1,.cycle 30,.cycle 8,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 19,.exposeCycle 1,.cycle
   30,.cycle 12,.cycle 20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 21,.exposeCycle 1,.cycle
   30,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 9,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle
   19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 20,.braid 0 0 0,.cycle 11,.cycle 22,.exposeCycle
   1,.cycle 30,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 18,.exposeCycle
   1,.cycle 30,.cycle 13,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 20,.braid 0 0 0,.cycle
   11,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 30,.cycle
   14,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 19,.braid 0 0 0,.cycle 12,.cycle
   15,.braid 0 0 0,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 17,.exposeCycle
   1,.cycle 30,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 18,.exposeCycle 1,.cycle 30,.cycle
   13,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 30,.cycle
   12,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 13,.braid 0 0 0,.cycle 18,.cycle
   15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle
   17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 12,.cancel 0 0,.cycle 17,.cycle 16,.insert 4
   .positive,.cycle 15,.cycle 17,.insert 3 .positive,.cycle 16,.cycle 18,.insert 2 .positive,.cycle
   17,.cycle 19,.insert 1 .positive,.cycle 18,.cycle 20,.insert 0 .positive,.cycle 19,.cycle
   15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 16,.exposeCycle 1,.cycle 38,.cycle 23,.cycle
   17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle 18,.braid 0 0 0,.cycle 21,.cycle 14,.exposeCycle
   1,.cycle 38,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 16,.braid 0 0 0,.cycle
   23,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 13,.exposeCycle 1,.cycle 38,.cycle
   26,.cycle 14,.braid 0 0 0,.cycle 25,.cycle 16,.exposeCycle 1,.cycle 38,.cycle 23,.cycle
   17,.exposeCycle 1,.cycle 38,.cycle 22,.cycle 12,.braid 0 0 0,.cycle 27,.cycle 14,.exposeCycle
   1,.cycle 38,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 16,.exposeCycle
   1,.cycle 38,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 38,.cycle 28,.cycle 12,.exposeCycle
   1,.cycle 38,.cycle 27,.cycle 13,.braid 0 0 0,.cycle 26,.cycle 15,.exposeCycle 1,.cycle 38,.cycle
   24,.cycle 10,.exposeCycle 1,.cycle 38,.cycle 29,.cycle 11,.braid 0 0 0,.cycle 28,.cycle
   13,.exposeCycle 1,.cycle 38,.cycle 26,.cycle 14,.exposeCycle 1,.cycle 38,.cycle 25,.cycle
   9,.cancel 0 0,.cycle 28,.cycle 8,.cancel 0 0,.cycle 27,.cycle 7,.cancel 0 0,.cycle 26,.cycle
   9,.insert 2 .positive,.cycle 26,.cycle 10,.insert 1 .positive,.cycle 27,.cycle 11,.insert 0
   .positive,.cycle 28,.cycle 8,.exposeCycle 1,.cycle 38,.cycle 31,.cycle 9,.braid 0 0 0,.cycle
   30,.cycle 7,.braid 0 0 0,.cycle 32,.cycle 9,.exposeCycle 1,.cycle 38,.cycle 30,.cycle 4,.cancel
   0 0,.cycle 33,.cycle 3,.cancel 0 0,.cycle 32,.cycle 2,.cancel 0 0,.cycle 31,.cycle 1,.cancel 0
   0,.cycle 30,.cancel 0 0,.cycle 29,.insert 4 .positive,.cycle 2,.cycle 30,.insert 3
   .positive,.cycle 3,.cycle 31,.insert 2 .positive,.cycle 4,.cycle 32,.insert 1 .positive,.cycle
   5,.cycle 33,.insert 0 .positive,.cycle 6,.cycle 34,.cycle 33,.cancel 0 0,.cycle 4,.cycle
   37,.insert 3 .positive,.cycle 2,.cycle 38,.insert 2 .positive,.cycle 3,.cycle 39,.insert 1
   .positive,.cycle 4,.cycle 36,.exposeCycle 1,.cycle 42,.cycle 7,.cycle 37,.exposeCycle 1,.cycle
   42,.cycle 6,.cycle 35,.exposeCycle 1,.cycle 42,.cycle 8,.cycle 33,.braid 0 0 0,.cycle 10,.cycle
   35,.braid 0 0 0,.cycle 8,.cycle 37,.braid 0 0 0,.cycle 6,.cycle 36,.exposeCycle 1,.cycle
   42,.cycle 7,.cycle 34,.exposeCycle 1,.cycle 42,.cycle 9,.cycle 35,.exposeCycle 1,.cycle
   42,.cycle 8,.cycle 30,.cancel 0 0,.cycle 11,.cycle 34,.insert 3 .positive,.cycle 9,.cycle
   35,.insert 2 .positive,.cycle 10,.cycle 36,.insert 1 .positive,.cycle 11,.cycle 33,.exposeCycle
   1,.cycle 46,.cycle 14,.cycle 34,.exposeCycle 1,.cycle 46,.cycle 13,.cycle 32,.exposeCycle
   1,.cycle 46,.cycle 15,.cycle 30,.braid 0 0 0,.cycle 17,.cycle 32,.braid 0 0 0,.cycle 15,.cycle
   34,.braid 0 0 0,.cycle 13,.cycle 33,.exposeCycle 1,.cycle 46,.cycle 14,.cycle 31,.exposeCycle
   1,.cycle 46,.cycle 16,.cycle 32,.exposeCycle 1,.cycle 46,.cycle 15,.cycle 27,.exposeCycle
   1,.cycle 46,.cycle 20,.cycle 28,.exposeCycle 1,.cycle 46,.cycle 19,.cycle 29,.braid 0 0 0,.cycle
   18,.cycle 31,.exposeCycle 1,.cycle 46,.cycle 16,.cycle 26,.exposeCycle 1,.cycle 46,.cycle
   21,.cycle 27,.braid 0 0 0,.cycle 20,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle
   30,.exposeCycle 1,.cycle 46,.cycle 17,.cycle 25,.exposeCycle 1,.cycle 46,.cycle 22,.cycle
   26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 27,.braid 0 0 0,.cycle 20,.cycle 29,.exposeCycle
   1,.cycle 46,.cycle 18,.cycle 24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle 25,.exposeCycle
   1,.cycle 46,.cycle 22,.cycle 26,.braid 0 0 0,.cycle 21,.cycle 28,.exposeCycle 1,.cycle 46,.cycle
   19,.cycle 23,.cancel 0 0,.cycle 22,.cycle 22,.cancel 0 0,.cycle 21,.cycle 25,.insert 3
   .positive,.cycle 20,.cycle 26,.insert 2 .positive,.cycle 21,.cycle 27,.insert 1 .positive,.cycle
   22,.cycle 28,.insert 0 .positive,.cycle 23,.cycle 24,.exposeCycle 1,.cycle 50,.cycle 27,.cycle
   25,.exposeCycle 1,.cycle 50,.cycle 26,.cycle 26,.braid 0 0 0,.cycle 25,.cycle 23,.exposeCycle
   1,.cycle 50,.cycle 28,.cycle 24,.braid 0 0 0,.cycle 27,.cycle 26,.exposeCycle 1,.cycle 50,.cycle
   25,.cycle 22,.braid 0 0 0,.cycle 29,.cycle 24,.exposeCycle 1,.cycle 50,.cycle 27,.cycle
   25,.exposeCycle 1,.cycle 50,.cycle 26,.cycle 20,.cancel 0 0,.cycle 29,.cycle 19,.cancel 0
   0,.cycle 28,.cycle 18,.cancel 0 0,.cycle 27,.cycle 17,.cancel 0 0,.cycle 26,.cycle 16,.cancel 0
   0,.cycle 25,.cycle 16,.insert 0 .positive,.cycle 27,.cycle 11,.exposeCycle 1,.cycle 42,.cycle
   32,.cycle 12,.braid 0 0 0,.cycle 31,.cycle 14,.exposeCycle 1,.cycle 42,.cycle 29,.cycle
   15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 10,.braid 0 0 0,.cycle 33,.cycle 12,.exposeCycle
   1,.cycle 42,.cycle 31,.cycle 13,.exposeCycle 1,.cycle 42,.cycle 30,.cycle 14,.exposeCycle
   1,.cycle 42,.cycle 29,.cycle 9,.exposeCycle 1,.cycle 42,.cycle 34,.cycle 8,.exposeCycle 1,.cycle
   42,.cycle 35,.cycle 7,.exposeCycle 1,.cycle 42,.cycle 36,.cycle 6,.exposeCycle 1,.cycle
   42,.cycle 37,.cycle 10,.braid 0 0 0,.cycle 33,.cycle 9,.exposeCycle 1,.cycle 42,.cycle 34,.cycle
   8,.exposeCycle 1,.cycle 42,.cycle 35,.cycle 12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle
   10,.braid 0 0 0,.cycle 33,.cycle 13,.exposeCycle 1,.cycle 42,.cycle 30,.cycle 12,.exposeCycle
   1,.cycle 42,.cycle 31,.cycle 9,.exposeCycle 1,.cycle 42,.cycle 34,.cycle 10,.braid 0 0 0,.cycle
   33,.cycle 7,.exposeCycle 1,.cycle 42,.cycle 36,.cycle 8,.braid 0 0 0,.cycle 35,.cycle
   10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 5,.exposeCycle 1,.cycle 42,.cycle 38,.cycle
   6,.braid 0 0 0,.cycle 37,.cycle 8,.exposeCycle 1,.cycle 42,.cycle 35,.cycle 9,.exposeCycle
   1,.cycle 42,.cycle 34,.cycle 4,.cancel 0 0,.cycle 37,.cycle 3,.cancel 0 0,.cycle 36,.cycle
   2,.cancel 0 0,.cycle 35,.cycle 1,.cancel 0 0,.cycle 34,.cancel 0 0,.cycle 5,.cycle 1], .trim 32
   false, .fixed 4 [.cycle 32,.insert 0 .negative,.cycle 2,.cycle 33,.insert 1 .negative,.cycle
   3,.cycle 34,.insert 2 .negative,.cycle 4,.cycle 35,.insert 3 .negative,.cycle 5,.cycle 36,.cycle
   35,.exposeCycle 1,.cycle 39,.cycle 5,.cycle 34,.exposeCycle 1,.cycle 39,.cycle 6,.cycle
   36,.exposeCycle 1,.cycle 39,.cycle 4,.cycle 37,.braid 0 0 0,.cycle 3,.cycle 35,.braid 0 0
   0,.cycle 5,.cycle 33,.braid 0 0 0,.cycle 7,.cycle 32,.exposeCycle 1,.cycle 39,.cycle 8,.cycle
   31,.exposeCycle 1,.cycle 39,.cycle 9,.cycle 37,.exposeCycle 1,.cycle 39,.cycle 3,.cycle
   35,.exposeCycle 1,.cycle 39,.cycle 5,.cycle 36,.exposeCycle 1,.cycle 39,.cycle 4,.cycle
   33,.braid 0 0 0,.cycle 7,.cycle 35,.exposeCycle 1,.cycle 39,.cycle 5,.cycle 32,.exposeCycle
   1,.cycle 39,.cycle 8,.cycle 33,.braid 0 0 0,.cycle 7,.cycle 26,.braid 0 0 0,.cycle 14,.cycle
   25,.exposeCycle 1,.cycle 39,.cycle 15,.cycle 24,.exposeCycle 1,.cycle 39,.cycle 16,.cycle
   28,.exposeCycle 1,.cycle 39,.cycle 12,.cycle 26,.braid 0 0 0,.cycle 14,.cycle 25,.exposeCycle
   1,.cycle 39,.cycle 15,.cycle 29,.exposeCycle 1,.cycle 39,.cycle 11,.cycle 28,.exposeCycle
   1,.cycle 39,.cycle 12,.cycle 26,.braid 0 0 0,.cycle 14,.cycle 30,.cancel 0 0,.cycle 8,.cycle
   29,.cancel 0 0,.cycle 7,.cycle 28,.cancel 0 0,.cycle 6,.cycle 27,.cancel 0 0,.cycle 5,.cycle
   27,.insert 3 .negative,.cycle 7,.cycle 19,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle
   33,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 33,.cycle 17,.cycle 21,.exposeCycle 1,.cycle
   33,.cycle 13,.cycle 19,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 33,.cycle
   16,.cycle 22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 21,.exposeCycle 1,.cycle 33,.cycle
   13,.cycle 19,.braid 0 0 0,.cycle 15,.cycle 23,.cancel 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle
   8,.cycle 21,.cancel 0 0,.cycle 7,.cycle 20,.cancel 0 0,.cycle 6,.cycle 20,.insert 3
   .negative,.cycle 8,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle
   11,.cycle 19,.exposeCycle 1,.cycle 27,.cycle 9,.cycle 15,.exposeCycle 1,.cycle 27,.cycle
   13,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle 11,.cycle
   14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 13,.cycle 17,.exposeCycle
   1,.cycle 27,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 27,.cycle 15,.cycle 14,.braid 0 0 0,.cycle
   14,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 8,.braid 0 0 0,.cycle 20,.cycle
   7,.exposeCycle 1,.cycle 27,.cycle 21,.cycle 6,.exposeCycle 1,.cycle 27,.cycle 22,.cycle
   10,.exposeCycle 1,.cycle 27,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 20,.cycle 7,.exposeCycle
   1,.cycle 27,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 27,.cycle 17,.cycle 10,.exposeCycle
   1,.cycle 27,.cycle 18,.cycle 8,.braid 0 0 0,.cycle 20,.cycle 12,.cancel 0 0,.cycle 14,.cycle
   11,.cancel 0 0,.cycle 13,.cycle 10,.cancel 0 0,.cycle 12,.cycle 6,.insert 1 .negative,.cycle
   18,.cycle 7,.insert 2 .negative,.cycle 19,.cycle 8,.insert 3 .negative,.cycle 20,.cycle
   4,.exposeCycle 1,.cycle 27,.cycle 24,.cycle 5,.exposeCycle 1,.cycle 27,.cycle 23,.cycle 6,.braid
   0 0 0,.cycle 22,.cycle 3,.cancel 0 0,.cycle 23,.cycle 2,.cancel 0 0,.cycle 22,.cycle 1,.cancel 0
   0,.cycle 21,.cancel 0 0,.cycle 20,.insert 0 .negative,.cycle 2,.cycle 21,.insert 1
   .negative,.cycle 3,.cycle 22,.insert 2 .negative,.cycle 4,.cycle 23,.insert 3 .negative,.cycle
   5,.cycle 24,.cycle 20,.braid 0 0 0,.cycle 8,.cycle 19,.exposeCycle 1,.cycle 27,.cycle 9,.cycle
   22,.exposeCycle 1,.cycle 27,.cycle 6,.cycle 20,.braid 0 0 0,.cycle 8,.cycle 23,.cancel 0
   0,.cycle 3,.cycle 22,.cancel 0 0,.cycle 2,.cycle 22,.insert 3 .negative,.cycle 4,.cycle
   18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle
   20,.braid 0 0 0,.cycle 6,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle 18,.exposeCycle
   1,.cycle 25,.cycle 8,.cycle 19,.braid 0 0 0,.cycle 7,.cycle 16,.braid 0 0 0,.cycle 10,.cycle
   18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle 19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle
   15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 16,.braid 0 0 0,.cycle 10,.cycle 18,.exposeCycle
   1,.cycle 25,.cycle 8,.cycle 14,.braid 0 0 0,.cycle 12,.cycle 16,.exposeCycle 1,.cycle 25,.cycle
   10,.cycle 17,.exposeCycle 1,.cycle 25,.cycle 9,.cycle 13,.braid 0 0 0,.cycle 13,.cycle
   15,.exposeCycle 1,.cycle 25,.cycle 11,.cycle 16,.exposeCycle 1,.cycle 25,.cycle 10,.cycle
   12,.exposeCycle 1,.cycle 25,.cycle 14,.cycle 13,.exposeCycle 1,.cycle 25,.cycle 13,.cycle
   14,.braid 0 0 0,.cycle 12,.cycle 7,.braid 0 0 0,.cycle 19,.cycle 6,.exposeCycle 1,.cycle
   25,.cycle 20,.cycle 5,.exposeCycle 1,.cycle 25,.cycle 21,.cycle 9,.exposeCycle 1,.cycle
   25,.cycle 17,.cycle 7,.braid 0 0 0,.cycle 19,.cycle 6,.exposeCycle 1,.cycle 25,.cycle 20,.cycle
   10,.exposeCycle 1,.cycle 25,.cycle 16,.cycle 9,.exposeCycle 1,.cycle 25,.cycle 17,.cycle
   7,.braid 0 0 0,.cycle 19,.cycle 11,.cancel 0 0,.cycle 13,.cycle 10,.cancel 0 0,.cycle 12,.cycle
   9,.cancel 0 0,.cycle 11,.cycle 4,.exposeCycle 1,.cycle 19,.cycle 16,.cycle 5,.braid 0 0 0,.cycle
   15,.cycle 7,.exposeCycle 1,.cycle 19,.cycle 13,.cycle 3,.cancel 0 0,.cycle 15,.cycle 2,.cancel 0
   0,.cycle 14,.cycle 1,.cancel 0 0,.cycle 13,.cancel 0 0]]

private def replay31 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]

private def replay32 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6, .cycle 5, .braid 1 1 1, .cycle 8, .exposeCycle 5], .flype 0 2 3 true,
   .fixed 5 [.braid 0 0 0, .cycle 6, .braid 1 1 5, .cycle 10, .braid 1 1 1, .cycle 2, .braid 1 1
   7], .trim 1 true]

private def replay33 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6,.cycle 2,.insert 3 .negative,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 8,.cycle 2,.insert 2 .positive,.cycle 13, .cycle 3,.exposeCycle 1,.cycle 14,.cycle
   1,.insert 3 .positive,.cycle 16,.cycle 2,.insert 4 .positive,.cycle 17, .cycle 3,.cycle 1,.braid
   0 0 0,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.cycle 4,.cancel 0 0,.cycle
   13,.exposeCycle 1,.cycle 16, .cycle 1,.braid 0 0 0, .cycle 17,.insert 4 .negative,.cycle
   2,.cycle 18,.insert 3 .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle
   20,.insert 1 .negative,.cycle 5,.cycle 21,.insert 0 .negative,.cycle 6,.cycle 22,.cycle
   21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle
   1,.cycle 26,.cycle 3,.cycle 25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle 20,.cancel 0 0,.cycle
   5,.cycle 19,.cancel 0 0,.cycle 4,.cycle 22,.insert 3 .negative,.cycle 3,.cycle 23,.insert 2
   .negative,.cycle 4,.cycle 24,.insert 1 .negative,.cycle 5,.cycle 25,.insert 0 .negative,.cycle
   6,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle
   9,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 21,.braid
   0 0 0,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 19,.braid 0 0 0,.cycle
   12,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle
   9,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 30,.cycle
   15,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 18,.braid 0 0 0,.cycle 13,.cycle
   17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 18,.braid 0 0 0,.cycle 13,.cycle 20,.exposeCycle
   1,.cycle 30,.cycle 11,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle
   13,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 14,.exposeCycle 1,.cycle 30,.cycle
   17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle
   15,.cycle 17,.braid 0 0 0,.cycle 14,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle
   14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 17,.exposeCycle
   1,.cycle 30,.cycle 14,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.exposeCycle
   1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.braid 0 0 0,.cycle
   16,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.braid 0 0 0,.cycle 17,.cycle
   10,.braid 0 0 0,.cycle 21,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.exposeCycle
   1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 9,.braid 0 0 0,.cycle
   22,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 8,.cancel 0 0,.cycle 21,.cycle 12,.insert
   3 .negative,.cycle 19,.cycle 13,.insert 2 .negative,.cycle 20,.cycle 14,.insert 1
   .negative,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 34,.cycle 24,.cycle 12,.exposeCycle 1,.cycle
   34,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 34,.cycle 25,.cycle 8,.braid 0 0 0,.cycle 27,.cycle
   10,.braid 0 0 0,.cycle 25,.cycle 12,.braid 0 0 0,.cycle 23,.cycle 11,.exposeCycle 1,.cycle
   34,.cycle 24,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle 10,.exposeCycle 1,.cycle
   34,.cycle 25,.cycle 5,.braid 0 0 0,.cycle 30,.cycle 7,.exposeCycle 1,.cycle 34,.cycle 28,.cycle
   8,.exposeCycle 1,.cycle 34,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle 26,.cycle
   4,.cancel 0 0,.cycle 29,.cycle 3,.cancel 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle 27,.cycle
   1,.cancel 0 0,.cycle 26,.cancel 0 0, .cycle 8], .flype 0 2 17 false, .fixed 5 [.cycle 25, .cycle
   25,.insert 0 .positive,.cycle 2,.cycle 26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 2
   .positive,.cycle 4,.cycle 28,.insert 3 .positive,.cycle 5,.cycle 29,.insert 4 .positive,.cycle
   6,.cycle 30,.cycle 25,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle
   23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle
   25,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle 28,.exposeCycle
   1,.cycle 34,.cycle 7,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle 25,.braid 0 0 0,.cycle
   10,.cycle 29,.cancel 0 0,.cycle 4,.cycle 28,.cancel 0 0,.cycle 3,.cycle 27,.cancel 0 0,.cycle
   2,.cycle 26,.cancel 0 0,.cycle 1,.cycle 26,.insert 3 .positive,.cycle 3,.cycle 27,.insert 4
   .positive,.cycle 4,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 23,.exposeCycle 1,.cycle
   30,.cycle 8,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 25,.braid 0 0 0,.cycle 6,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle
   23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 24,.braid 0 0 0,.cycle 7,.cycle 20,.exposeCycle
   1,.cycle 30,.cycle 11,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.braid 0 0 0,.cycle
   9,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 16,.cycle
   14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle
   17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 14,.exposeCycle
   1,.cycle 30,.cycle 17,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 17,.exposeCycle
   1,.cycle 30,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 19,.cancel 0 0,.cycle 10,.cycle
   18,.cancel 0 0,.cycle 9,.cycle 17,.cancel 0 0,.cycle 8,.cycle 17,.insert 4 .positive,.cycle
   10,.cycle 12,.exposeCycle 1,.cycle 26,.cycle 15,.cycle 11,.exposeCycle 1,.cycle 26,.cycle
   16,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 13,.exposeCycle 1,.cycle 26,.cycle
   14,.cycle 14,.braid 0 0 0,.cycle 13,.cycle 12,.braid 0 0 0,.cycle 15,.cycle 16,.exposeCycle
   1,.cycle 26,.cycle 11,.cycle 14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 15,.exposeCycle
   1,.cycle 26,.cycle 12,.cycle 11,.exposeCycle 1,.cycle 26,.cycle 16,.cycle 12,.braid 0 0 0,.cycle
   15,.cycle 14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 9,.braid 0 0 0,.cycle 18,.cycle
   11,.exposeCycle 1,.cycle 26,.cycle 16,.cycle 12,.exposeCycle 1,.cycle 26,.cycle 15,.cycle
   13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19,.cycle
   9,.braid 0 0 0,.cycle 18,.cycle 11,.exposeCycle 1,.cycle 26,.cycle 16,.cycle 12,.exposeCycle
   1,.cycle 26,.cycle 15,.cycle 7,.braid 0 0 0,.cycle 20,.cycle 9,.exposeCycle 1,.cycle 26,.cycle
   18,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 26,.cycle
   16,.cycle 6,.braid 0 0 0,.cycle 21,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19,.cycle
   9,.exposeCycle 1,.cycle 26,.cycle 18,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle
   5,.exposeCycle 1,.cycle 26,.cycle 22,.cycle 6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle
   7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 8,.braid 0 0 0,.cycle 19,.cycle 4,.cancel 0 0,.cycle
   21,.cycle 3,.cancel 0 0,.cycle 20,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle
   18,.cancel 0 0, .cycle 13,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 1,.cancel 0 0],
   .flype 0 2 3 true, .fixed 5 [.cycle 2,.insert 0 .negative,.cycle 13,.braid 0 0 0, .cycle
   14,.exposeCycle 1,.cycle 14,.cycle 1,.exposeCycle 1,.cycle 14,.cycle 14,.cycle 2,.exposeCycle
   1,.cycle 14,.cycle 13, .cycle 14,.exposeCycle 1,.cycle 14,.cycle 1,.exposeCycle 1,.cycle
   14,.cycle 14,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13, .cycle 14,.cycle 1,.braid 0 0 0,.cycle
   14,.exposeCycle 1,.cycle 14,.cycle 4,.insert 2 .negative,.cycle 13,.cycle 5,.insert 1
   .negative,.cycle 14,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.cycle 1,.braid 0 0 0,.cycle
   18,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 2,.exposeCycle 1,.cycle 18,.cycle 17,.braid 0 0 0,
   .cycle 19,.insert 0 .positive,.cycle 2,.cycle 20,.insert 1 .positive,.cycle 3,.cycle 21,.insert
   2 .positive,.cycle 4,.cycle 22,.insert 3 .positive,.cycle 5,.cycle 23,.insert 4 .positive,.cycle
   6,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle 22,.exposeCycle 1,.cycle
   28,.cycle 7,.cycle 24,.exposeCycle 1,.cycle 28,.cycle 5,.cycle 25,.exposeCycle 1,.cycle
   28,.cycle 4,.cycle 26,.braid 0 0 0,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle
   24,.braid 0 0 0,.cycle 5,.cycle 26,.exposeCycle 1,.cycle 28,.cycle 3,.cycle 21,.exposeCycle
   1,.cycle 28,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 28,.cycle 7,.cycle 23,.exposeCycle 1,.cycle
   28,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 5,.cycle 20,.exposeCycle 1,.cycle 28,.cycle 9,.cycle
   21,.braid 0 0 0,.cycle 8,.cycle 19,.braid 0 0 0,.cycle 10,.cycle 18,.exposeCycle 1,.cycle
   28,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle 24,.exposeCycle 1,.cycle
   28,.cycle 5,.cycle 21,.exposeCycle 1,.cycle 28,.cycle 8,.cycle 22,.exposeCycle 1,.cycle
   28,.cycle 7,.cycle 23,.exposeCycle 1,.cycle 28,.cycle 6,.cycle 19,.braid 0 0 0,.cycle 10,.cycle
   21,.exposeCycle 1,.cycle 28,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 28,.cycle 7,.cycle
   18,.insert 1 .positive,.cycle 13,.cycle 19,.insert 2 .positive,.cycle 14,.cycle 20,.insert 3
   .positive,.cycle 15,.cycle 21,.insert 4 .positive,.cycle 16,.cycle 17,.insert 1 .positive,.cycle
   22,.cycle 18,.insert 2 .positive,.cycle 23,.cycle 19,.insert 3 .positive,.cycle 24,.cycle
   20,.insert 4 .positive,.cycle 25,.cycle 16,.insert 1 .positive,.cycle 31,.cycle 17,.insert 2
   .positive,.cycle 32,.cycle 18,.insert 3 .positive,.cycle 33,.cycle 19,.insert 4 .positive,.cycle
   34,.cycle 14,.exposeCycle 1,.cycle 52,.cycle 39,.cycle 15,.exposeCycle 1,.cycle 52,.cycle
   38,.cycle 16,.exposeCycle 1,.cycle 52,.cycle 37,.cycle 17,.braid 0 0 0,.cycle 36,.cycle
   13,.exposeCycle 1,.cycle 52,.cycle 40,.cycle 14,.exposeCycle 1,.cycle 52,.cycle 39,.cycle
   15,.braid 0 0 0,.cycle 38,.cycle 17,.exposeCycle 1,.cycle 52,.cycle 36,.cycle 9,.braid 0 0
   0,.cycle 44,.cycle 8,.exposeCycle 1,.cycle 52,.cycle 45,.cycle 11,.exposeCycle 1,.cycle
   52,.cycle 42,.cycle 9,.braid 0 0 0,.cycle 44,.cycle 12,.cancel 0 0,.cycle 39,.cycle 11,.cancel 0
   0,.cycle 38,.cycle 11,.insert 3 .positive,.cycle 40,.cycle 12,.insert 4 .positive,.cycle
   41,.cycle 5,.braid 0 0 0,.cycle 48,.cycle 7,.cancel 0 0,.cycle 44,.cycle 6,.cancel 0 0,.cycle
   43,.cycle 6,.insert 1 .positive,.cycle 45,.cycle 7,.insert 2 .positive,.cycle 46,.cycle
   8,.insert 3 .positive,.cycle 47,.cycle 9,.insert 4 .positive,.cycle 48,.cycle 4,.cancel 0
   0,.cycle 51,.cycle 3,.cancel 0 0,.cycle 50,.cycle 2,.cancel 0 0,.cycle 49,.cycle 1,.cancel 0
   0,.cycle 48,.cancel 0 0,.cycle 47,.insert 0 .positive,.cycle 2,.cycle 48,.insert 1
   .positive,.cycle 3,.cycle 49,.insert 2 .positive,.cycle 4,.cycle 50,.insert 3 .positive,.cycle
   5,.cycle 51,.insert 4 .positive,.cycle 6,.cycle 52,.cycle 51,.exposeCycle 1,.cycle 56,.cycle
   6,.cycle 50,.exposeCycle 1,.cycle 56,.cycle 7,.cycle 49,.exposeCycle 1,.cycle 56,.cycle 8,.cycle
   52,.exposeCycle 1,.cycle 56,.cycle 5,.cycle 53,.braid 0 0 0,.cycle 4,.cycle 51,.braid 0 0
   0,.cycle 6,.cycle 55,.exposeCycle 1,.cycle 56,.cycle 2,.cycle 53,.exposeCycle 1,.cycle 56,.cycle
   4,.cycle 54,.exposeCycle 1,.cycle 56,.cycle 3,.cycle 50,.exposeCycle 1,.cycle 56,.cycle 7,.cycle
   51,.braid 0 0 0,.cycle 6,.cycle 53,.exposeCycle 1,.cycle 56,.cycle 4,.cycle 46,.braid 0 0
   0,.cycle 11,.cycle 48,.cancel 0 0,.cycle 7,.cycle 47,.cancel 0 0,.cycle 6,.cycle 47,.insert 1
   .positive,.cycle 8,.cycle 48,.insert 2 .positive,.cycle 9,.cycle 49,.insert 3 .positive,.cycle
   10,.cycle 50,.insert 4 .positive,.cycle 11,.cycle 40,.braid 0 0 0,.cycle 21,.cycle
   39,.exposeCycle 1,.cycle 60,.cycle 22,.cycle 38,.exposeCycle 1,.cycle 60,.cycle 23,.cycle
   37,.exposeCycle 1,.cycle 60,.cycle 24,.cycle 42,.exposeCycle 1,.cycle 60,.cycle 19,.cycle
   40,.braid 0 0 0,.cycle 21,.cycle 39,.exposeCycle 1,.cycle 60,.cycle 22,.cycle 38,.exposeCycle
   1,.cycle 60,.cycle 23,.cycle 43,.exposeCycle 1,.cycle 60,.cycle 18,.cycle 42,.exposeCycle
   1,.cycle 60,.cycle 19,.cycle 40,.braid 0 0 0,.cycle 21,.cycle 39,.exposeCycle 1,.cycle 60,.cycle
   22,.cycle 44,.exposeCycle 1,.cycle 60,.cycle 17,.cycle 43,.exposeCycle 1,.cycle 60,.cycle
   18,.cycle 42,.exposeCycle 1,.cycle 60,.cycle 19,.cycle 40,.braid 0 0 0,.cycle 21,.cycle
   45,.cancel 0 0,.cycle 14,.cycle 44,.cancel 0 0,.cycle 13,.cycle 43,.cancel 0 0,.cycle 12,.cycle
   42,.cancel 0 0,.cycle 11,.cycle 31,.braid 0 0 0,.cycle 22,.cycle 30,.exposeCycle 1,.cycle
   52,.cycle 23,.cycle 29,.exposeCycle 1,.cycle 52,.cycle 24,.cycle 28,.exposeCycle 1,.cycle
   52,.cycle 25,.cycle 33,.exposeCycle 1,.cycle 52,.cycle 20,.cycle 31,.braid 0 0 0,.cycle
   22,.cycle 30,.exposeCycle 1,.cycle 52,.cycle 23,.cycle 29,.exposeCycle 1,.cycle 52,.cycle
   24,.cycle 34,.exposeCycle 1,.cycle 52,.cycle 19,.cycle 33,.exposeCycle 1,.cycle 52,.cycle
   20,.cycle 31,.braid 0 0 0,.cycle 22,.cycle 30,.exposeCycle 1,.cycle 52,.cycle 23,.cycle
   35,.exposeCycle 1,.cycle 52,.cycle 18,.cycle 34,.exposeCycle 1,.cycle 52,.cycle 19,.cycle
   33,.exposeCycle 1,.cycle 52,.cycle 20,.cycle 31,.braid 0 0 0,.cycle 22,.cycle 36,.cancel 0
   0,.cycle 15,.cycle 35,.cancel 0 0,.cycle 14,.cycle 34,.cancel 0 0,.cycle 13,.cycle 33,.cancel 0
   0,.cycle 12,.cycle 22,.braid 0 0 0,.cycle 23,.cycle 21,.exposeCycle 1,.cycle 44,.cycle 24,.cycle
   20,.exposeCycle 1,.cycle 44,.cycle 25,.cycle 19,.exposeCycle 1,.cycle 44,.cycle 26,.cycle
   24,.exposeCycle 1,.cycle 44,.cycle 21,.cycle 22,.braid 0 0 0,.cycle 23,.cycle 21,.exposeCycle
   1,.cycle 44,.cycle 24,.cycle 20,.exposeCycle 1,.cycle 44,.cycle 25,.cycle 25,.exposeCycle
   1,.cycle 44,.cycle 20,.cycle 24,.exposeCycle 1,.cycle 44,.cycle 21,.cycle 22,.braid 0 0 0,.cycle
   23,.cycle 21,.exposeCycle 1,.cycle 44,.cycle 24,.cycle 26,.exposeCycle 1,.cycle 44,.cycle
   19,.cycle 25,.exposeCycle 1,.cycle 44,.cycle 20,.cycle 24,.exposeCycle 1,.cycle 44,.cycle
   21,.cycle 22,.braid 0 0 0,.cycle 23,.cycle 27,.cancel 0 0,.cycle 16,.cycle 26,.cancel 0 0,.cycle
   15,.cycle 25,.cancel 0 0,.cycle 14,.cycle 24,.cancel 0 0,.cycle 13,.cycle 18,.exposeCycle
   1,.cycle 36,.cycle 19,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 20,.braid 0 0 0,.cycle
   17,.cycle 22,.exposeCycle 1,.cycle 36,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 36,.cycle
   20,.cycle 18,.braid 0 0 0,.cycle 19,.cycle 20,.exposeCycle 1,.cycle 36,.cycle 17,.cycle
   21,.exposeCycle 1,.cycle 36,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle
   15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle
   17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle
   18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 19,.braid 0 0 0,.cycle 18,.cycle 17,.braid 0 0
   0,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 15,.braid 0 0 0,.cycle 22,.cycle
   17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle
   13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle
   15,.braid 0 0 0,.cycle 22,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 12,.exposeCycle
   1,.cycle 36,.cycle 25,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle 14,.exposeCycle
   1,.cycle 36,.cycle 23,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 11,.exposeCycle 1,.cycle 36,.cycle
   26,.cycle 10,.exposeCycle 1,.cycle 36,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 36,.cycle
   28,.cycle 12,.exposeCycle 1,.cycle 36,.cycle 25,.cycle 11,.exposeCycle 1,.cycle 36,.cycle
   26,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle 14,.braid 0 0 0,.cycle 23,.cycle
   12,.braid 0 0 0,.cycle 25,.cycle 10,.braid 0 0 0,.cycle 27,.cycle 8,.braid 0 0 0,.cycle
   29,.cycle 10,.exposeCycle 1,.cycle 36,.cycle 27,.cycle 12,.exposeCycle 1,.cycle 36,.cycle
   25,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 13,.exposeCycle 1,.cycle 36,.cycle
   24,.cycle 11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle 12,.exposeCycle 1,.cycle 36,.cycle
   25,.cycle 7,.exposeCycle 1,.cycle 36,.cycle 30,.cycle 8,.braid 0 0 0,.cycle 29,.cycle
   10,.exposeCycle 1,.cycle 36,.cycle 27,.cycle 11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle
   6,.exposeCycle 1,.cycle 36,.cycle 31,.cycle 7,.exposeCycle 1,.cycle 36,.cycle 30,.cycle 8,.braid
   0 0 0,.cycle 29,.cycle 10,.exposeCycle 1,.cycle 36,.cycle 27,.cycle 5,.exposeCycle 1,.cycle
   36,.cycle 32,.cycle 6,.exposeCycle 1,.cycle 36,.cycle 31,.cycle 7,.exposeCycle 1,.cycle
   36,.cycle 30,.cycle 8,.braid 0 0 0,.cycle 29,.cycle 4,.cancel 0 0,.cycle 31,.cycle 3,.cancel 0
   0,.cycle 30,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0 0,.cycle 4],
   .trim 26 true, .fixed 4 [.cycle 3,.cycle 22,.cancel 0 0,.cycle 2,.cycle 21,.cancel 0 0,.cycle
   1,.cycle 20,.cancel 0 0,.cycle 20,.insert 3 .negative,.cycle 2,.cycle 21,.insert 2
   .negative,.cycle 3,.cycle 22,.insert 1 .negative,.cycle 4,.cycle 23,.insert 0 .negative,.cycle
   5,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 27,.cycle 5,.cycle 22,.exposeCycle 1,.cycle
   27,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 4,.cycle 26,.exposeCycle 1,.cycle 27,.cycle 2,.cycle
   23,.exposeCycle 1,.cycle 27,.cycle 5,.cycle 24,.braid 0 0 0,.cycle 4,.cycle 21,.exposeCycle
   1,.cycle 27,.cycle 7,.cycle 22,.braid 0 0 0,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 27,.cycle
   4,.cycle 20,.cancel 0 0,.cycle 6,.cycle 19,.cancel 0 0,.cycle 5,.cycle 18,.cancel 0 0,.cycle
   4,.cycle 13,.cancel 0 0,.cycle 7,.cycle 16,.insert 3 .negative,.cycle 6,.cycle 17,.insert 2
   .negative,.cycle 7,.cycle 18,.insert 1 .negative,.cycle 8,.cycle 19,.insert 0 .negative,.cycle
   9,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 27,.cycle
   12,.cycle 17,.braid 0 0 0,.cycle 11,.cycle 14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle
   15,.braid 0 0 0,.cycle 13,.cycle 17,.exposeCycle 1,.cycle 27,.cycle 11,.cycle 13,.braid 0 0
   0,.cycle 15,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 16,.exposeCycle 1,.cycle
   27,.cycle 12,.cycle 12,.cancel 0 0,.cycle 14,.cycle 15,.insert 3 .negative,.cycle 13,.cycle
   16,.insert 2 .negative,.cycle 14,.cycle 17,.insert 1 .negative,.cycle 15,.cycle 18,.insert 0
   .negative,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 33,.cycle 20,.cycle 15,.exposeCycle 1,.cycle
   33,.cycle 19,.cycle 16,.braid 0 0 0,.cycle 18,.cycle 13,.exposeCycle 1,.cycle 33,.cycle
   21,.cycle 14,.braid 0 0 0,.cycle 20,.cycle 16,.exposeCycle 1,.cycle 33,.cycle 18,.cycle
   12,.braid 0 0 0,.cycle 22,.cycle 14,.exposeCycle 1,.cycle 33,.cycle 20,.cycle 15,.exposeCycle
   1,.cycle 33,.cycle 19,.cycle 11,.cancel 0 0,.cycle 21,.cycle 14,.insert 3 .negative,.cycle
   20,.cycle 15,.insert 2 .negative,.cycle 21,.cycle 16,.insert 1 .negative,.cycle 22,.cycle
   17,.insert 0 .negative,.cycle 23,.cycle 13,.exposeCycle 1,.cycle 39,.cycle 27,.cycle
   14,.exposeCycle 1,.cycle 39,.cycle 26,.cycle 15,.braid 0 0 0,.cycle 25,.cycle 12,.exposeCycle
   1,.cycle 39,.cycle 28,.cycle 13,.braid 0 0 0,.cycle 27,.cycle 15,.exposeCycle 1,.cycle 39,.cycle
   25,.cycle 11,.braid 0 0 0,.cycle 29,.cycle 13,.exposeCycle 1,.cycle 39,.cycle 27,.cycle
   14,.exposeCycle 1,.cycle 39,.cycle 26,.cycle 10,.exposeCycle 1,.cycle 39,.cycle 30,.cycle
   11,.braid 0 0 0,.cycle 29,.cycle 13,.exposeCycle 1,.cycle 39,.cycle 27,.cycle 9,.exposeCycle
   1,.cycle 39,.cycle 31,.cycle 10,.exposeCycle 1,.cycle 39,.cycle 30,.cycle 11,.braid 0 0 0,.cycle
   29,.cycle 8,.braid 0 0 0,.cycle 32,.cycle 7,.exposeCycle 1,.cycle 39,.cycle 33,.cycle
   6,.exposeCycle 1,.cycle 39,.cycle 34,.cycle 5,.exposeCycle 1,.cycle 39,.cycle 35,.cycle
   10,.exposeCycle 1,.cycle 39,.cycle 30,.cycle 8,.braid 0 0 0,.cycle 32,.cycle 7,.exposeCycle
   1,.cycle 39,.cycle 33,.cycle 11,.exposeCycle 1,.cycle 39,.cycle 29,.cycle 10,.exposeCycle
   1,.cycle 39,.cycle 30,.cycle 8,.braid 0 0 0,.cycle 32,.cycle 6,.braid 0 0 0,.cycle 34,.cycle
   8,.exposeCycle 1,.cycle 39,.cycle 32,.cycle 4,.braid 0 0 0,.cycle 36,.cycle 6,.exposeCycle
   1,.cycle 39,.cycle 34,.cycle 7,.exposeCycle 1,.cycle 39,.cycle 33,.cycle 3,.cancel 0 0,.cycle
   35,.cycle 2,.cancel 0 0,.cycle 34,.cycle 1,.cancel 0 0,.cycle 33,.cancel 0 0,.cycle 32,.insert 3
   .negative,.cycle 2,.cycle 33,.insert 2 .negative,.cycle 3,.cycle 34,.insert 1 .negative,.cycle
   4,.cycle 35,.insert 0 .negative,.cycle 5,.cycle 36,.cycle 35,.braid 0 0 0,.cycle 5,.cycle
   34,.exposeCycle 1,.cycle 39,.cycle 6,.cycle 37,.exposeCycle 1,.cycle 39,.cycle 3,.cycle
   35,.braid 0 0 0,.cycle 5,.cycle 33,.braid 0 0 0,.cycle 7,.cycle 38,.exposeCycle 1,.cycle
   39,.cycle 2,.cycle 37,.exposeCycle 1,.cycle 39,.cycle 3,.cycle 35,.exposeCycle 1,.cycle
   39,.cycle 5,.cycle 36,.exposeCycle 1,.cycle 39,.cycle 4,.cycle 32,.exposeCycle 1,.cycle
   39,.cycle 8,.cycle 33,.exposeCycle 1,.cycle 39,.cycle 7,.cycle 34,.braid 0 0 0,.cycle 6,.cycle
   31,.cancel 0 0,.cycle 7,.cycle 30,.cancel 0 0,.cycle 6,.cycle 29,.cancel 0 0,.cycle 5,.cycle
   28,.cancel 0 0,.cycle 4,.cycle 28,.insert 0 .negative,.cycle 6,.cycle 24,.cancel 0 0,.cycle
   8,.cycle 23,.cancel 0 0,.cycle 7,.cycle 22,.cancel 0 0,.cycle 6,.cycle 21,.cancel 0 0,.cycle
   5,.cycle 21,.insert 0 .negative,.cycle 7,.cycle 17,.cancel 0 0,.cycle 9,.cycle 16,.cancel 0
   0,.cycle 8,.cycle 15,.cancel 0 0,.cycle 7,.cycle 14,.cancel 0 0,.cycle 6,.cycle 14,.insert 0
   .negative,.cycle 8,.cycle 10,.braid 0 0 0,.cycle 12,.cycle 12,.exposeCycle 1,.cycle 21,.cycle
   10,.cycle 13,.exposeCycle 1,.cycle 21,.cycle 9,.cycle 9,.exposeCycle 1,.cycle 21,.cycle
   13,.cycle 10,.braid 0 0 0,.cycle 12,.cycle 12,.exposeCycle 1,.cycle 21,.cycle 10,.cycle
   8,.cancel 0 0,.cycle 12,.cycle 7,.cancel 0 0,.cycle 11,.cycle 6,.cancel 0 0,.cycle 10,.cycle
   7,.insert 1 .negative,.cycle 11,.cycle 8,.insert 0 .negative,.cycle 12,.cycle 6,.braid 0 0
   0,.cycle 14,.cycle 3,.cancel 0 0,.cycle 15,.cycle 2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0
   0,.cycle 13,.cancel 0 0]]

private def replay34 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 4,.exposeCycle 1,.cycle 14,
   .cycle 10,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11, .cycle 2], .flype 0 2 11 false, .fixed 5
   [.cycle 13, .cycle 11,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 3,.cancel 0 0, .cycle
   7,.cycle 2,.insert 2 .negative,.cycle 13, .cycle 5,.cycle 2,.exposeCycle 1,.cycle 14,.cycle
   13,.cycle 3,.insert 3 .negative,.cycle 14,.cycle 4,.insert 4 .negative,.cycle 15, .cycle
   5,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 15, .cycle 11,.cycle 2,.braid 0 0 0,.cycle 15,.cycle
   1,.exposeCycle 1,.cycle 16,.cycle 16,.cycle 4,.exposeCycle 1,.cycle 16,.cycle 13,.cycle 2,.braid
   0 0 0,.cycle 15,.cycle 6,.insert 3 .positive,.cycle 13,.cycle 4,.braid 0 0 0,.cycle 15,.cycle
   3,.exposeCycle 1,.cycle 18,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18, .cycle 5,.braid 0 0 0,
   .cycle 13,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18,.cycle 3,.cancel 0 0,.cycle
   14,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15, .cycle 3,.cancel 0 0, .cycle 7,.cycle 2,.insert
   1 .positive,.cycle 15,.braid 0 0 0, .cycle 4,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle
   1,.exposeCycle 1,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 16,.cycle 1,.insert 3
   .negative,.cycle 18,.cycle 2,.insert 4 .negative,.cycle 19, .cycle 3,.cycle 5,.braid 0 0
   0,.cycle 16,.cycle 4,.exposeCycle 1,.cycle 20,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 20,.cycle
   18,.cycle 7,.exposeCycle 1,.cycle 20,.cycle 14,.cycle 5,.braid 0 0 0,.cycle 16,.cycle 7,.braid 0
   0 0,.cycle 14,.cycle 6,.exposeCycle 1,.cycle 20,.cycle 15,.cycle 4,.exposeCycle 1,.cycle
   20,.cycle 17,.cycle 5,.exposeCycle 1,.cycle 20,.cycle 16,.cycle 2,.exposeCycle 1,.cycle
   20,.cycle 19,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 19,.cycle 4,.exposeCycle 1,.cycle
   20,.cycle 17,.cycle 1,.exposeCycle 1,.cycle 20,.cycle 20,.cycle 2,.braid 0 0 0,.cycle 19, .cycle
   15,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle 1,.exposeCycle 1,.cycle 20,.cycle
   20,.exposeCycle 1,.cycle 20,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.cycle 2,.exposeCycle
   1,.cycle 20,.cycle 19,.cycle 4,.exposeCycle 1,.cycle 20,.cycle 17,.cycle 3,.exposeCycle 1,.cycle
   20,.cycle 18,.cycle 1,.exposeCycle 1,.cycle 20,.cycle 20,.cycle 2,.exposeCycle 1,.cycle
   20,.cycle 19, .cycle 3,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle
   1,.exposeCycle 1,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 20,.cycle 3,.exposeCycle 1,.cycle
   20,.cycle 18,.cycle 4,.exposeCycle 1,.cycle 20,.cycle 17,.cycle 6,.insert 1 .positive,.cycle
   17,.cycle 7,.insert 0 .positive,.cycle 18,.cycle 5,.braid 0 0 0,.cycle 20,.cycle 4,.exposeCycle
   1,.cycle 24,.cycle 21,.cycle 5,.exposeCycle 1,.cycle 24,.cycle 20,.cycle 2,.braid 0 0 0,.cycle
   23,.cycle 4,.exposeCycle 1,.cycle 24,.cycle 21,.cycle 1,.exposeCycle 1,.cycle 24,.cycle
   24,.cycle 2,.braid 0 0 0,.cycle 23, .cycle 25,.insert 0 .negative,.cycle 2,.cycle 26,.insert 1
   .negative,.cycle 3,.cycle 27,.insert 2 .negative,.cycle 4,.cycle 28,.insert 3 .negative,.cycle
   5,.cycle 29,.insert 4 .negative,.cycle 6,.cycle 30,.cycle 29,.exposeCycle 1,.cycle 34,.cycle
   6,.cycle 28,.exposeCycle 1,.cycle 34,.cycle 7,.cycle 30,.exposeCycle 1,.cycle 34,.cycle 5,.cycle
   31,.exposeCycle 1,.cycle 34,.cycle 4,.cycle 32,.braid 0 0 0,.cycle 3,.cycle 29,.exposeCycle
   1,.cycle 34,.cycle 6,.cycle 30,.braid 0 0 0,.cycle 5,.cycle 32,.exposeCycle 1,.cycle 34,.cycle
   3,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle 28,.exposeCycle 1,.cycle 34,.cycle 7,.cycle
   29,.exposeCycle 1,.cycle 34,.cycle 6,.cycle 30,.braid 0 0 0,.cycle 5,.cycle 26,.cancel 0
   0,.cycle 7,.cycle 26,.insert 0 .negative,.cycle 9,.cycle 27,.insert 1 .negative,.cycle 10,.cycle
   28,.insert 2 .negative,.cycle 11,.cycle 29,.insert 3 .negative,.cycle 12,.cycle 30,.insert 4
   .negative,.cycle 13,.cycle 25,.cancel 0 0,.cycle 16,.cycle 25,.insert 0 .negative,.cycle
   18,.cycle 26,.insert 1 .negative,.cycle 19,.cycle 27,.insert 2 .negative,.cycle 20,.cycle
   28,.insert 3 .negative,.cycle 21,.cycle 29,.insert 4 .negative,.cycle 22,.cycle 24,.cancel 0
   0,.cycle 25,.cycle 24,.insert 0 .negative,.cycle 27,.cycle 25,.insert 1 .negative,.cycle
   28,.cycle 26,.insert 2 .negative,.cycle 29,.cycle 27,.insert 3 .negative,.cycle 30,.cycle
   28,.insert 4 .negative,.cycle 31,.cycle 23,.exposeCycle 1,.cycle 58,.cycle 36,.cycle
   24,.exposeCycle 1,.cycle 58,.cycle 35,.cycle 25,.braid 0 0 0,.cycle 34,.cycle 27,.exposeCycle
   1,.cycle 58,.cycle 32,.cycle 22,.exposeCycle 1,.cycle 58,.cycle 37,.cycle 23,.exposeCycle
   1,.cycle 58,.cycle 36,.cycle 24,.exposeCycle 1,.cycle 58,.cycle 35,.cycle 25,.braid 0 0 0,.cycle
   34,.cycle 21,.exposeCycle 1,.cycle 58,.cycle 38,.cycle 20,.exposeCycle 1,.cycle 58,.cycle
   39,.cycle 19,.exposeCycle 1,.cycle 58,.cycle 40,.cycle 22,.exposeCycle 1,.cycle 58,.cycle
   37,.cycle 21,.exposeCycle 1,.cycle 58,.cycle 38,.cycle 23,.exposeCycle 1,.cycle 58,.cycle
   36,.cycle 24,.braid 0 0 0,.cycle 35,.cycle 22,.braid 0 0 0,.cycle 37,.cycle 20,.braid 0 0
   0,.cycle 39,.cycle 18,.braid 0 0 0,.cycle 41,.cycle 20,.exposeCycle 1,.cycle 58,.cycle 39,.cycle
   22,.exposeCycle 1,.cycle 58,.cycle 37,.cycle 24,.exposeCycle 1,.cycle 58,.cycle 35,.cycle
   23,.exposeCycle 1,.cycle 58,.cycle 36,.cycle 21,.exposeCycle 1,.cycle 58,.cycle 38,.cycle
   22,.exposeCycle 1,.cycle 58,.cycle 37,.cycle 17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle
   18,.braid 0 0 0,.cycle 41,.cycle 20,.exposeCycle 1,.cycle 58,.cycle 39,.cycle 21,.exposeCycle
   1,.cycle 58,.cycle 38,.cycle 16,.exposeCycle 1,.cycle 58,.cycle 43,.cycle 17,.exposeCycle
   1,.cycle 58,.cycle 42,.cycle 18,.braid 0 0 0,.cycle 41,.cycle 20,.exposeCycle 1,.cycle 58,.cycle
   39,.cycle 15,.exposeCycle 1,.cycle 58,.cycle 44,.cycle 16,.exposeCycle 1,.cycle 58,.cycle
   43,.cycle 17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle 18,.braid 0 0 0,.cycle 41,.cycle
   12,.braid 0 0 0,.cycle 47,.cycle 14,.cancel 0 0,.cycle 43,.cycle 14,.insert 2 .negative,.cycle
   45,.cycle 15,.insert 3 .negative,.cycle 46,.cycle 16,.insert 4 .negative,.cycle 47,.cycle
   7,.braid 0 0 0,.cycle 56,.cycle 6,.exposeCycle 1,.cycle 62,.cycle 57,.cycle 5,.exposeCycle
   1,.cycle 62,.cycle 58,.cycle 9,.exposeCycle 1,.cycle 62,.cycle 54,.cycle 7,.braid 0 0 0,.cycle
   56,.cycle 6,.exposeCycle 1,.cycle 62,.cycle 57,.cycle 10,.exposeCycle 1,.cycle 62,.cycle
   53,.cycle 9,.exposeCycle 1,.cycle 62,.cycle 54,.cycle 7,.braid 0 0 0,.cycle 56,.cycle 11,.cancel
   0 0,.cycle 50,.cycle 10,.cancel 0 0,.cycle 49,.cycle 9,.cancel 0 0,.cycle 48,.cycle 8,.cancel 0
   0,.cycle 47,.cycle 8,.insert 3 .negative,.cycle 49,.cycle 9,.insert 4 .negative,.cycle 50,.cycle
   4,.cancel 0 0,.cycle 53,.cycle 3,.cancel 0 0,.cycle 52,.cycle 2,.cancel 0 0,.cycle 51,.cycle
   1,.cancel 0 0,.cycle 50,.cancel 0 0,.cycle 49,.insert 0 .negative,.cycle 2,.cycle 50,.insert 1
   .negative,.cycle 3,.cycle 51,.insert 2 .negative,.cycle 4,.cycle 52,.insert 3 .negative,.cycle
   5,.cycle 53,.insert 4 .negative,.cycle 6,.cycle 54,.cycle 53,.exposeCycle 1,.cycle 58,.cycle
   6,.cycle 52,.exposeCycle 1,.cycle 58,.cycle 7,.cycle 51,.exposeCycle 1,.cycle 58,.cycle 8,.cycle
   54,.exposeCycle 1,.cycle 58,.cycle 5,.cycle 55,.braid 0 0 0,.cycle 4,.cycle 53,.braid 0 0
   0,.cycle 6,.cycle 57,.exposeCycle 1,.cycle 58,.cycle 2,.cycle 55,.exposeCycle 1,.cycle 58,.cycle
   4,.cycle 56,.exposeCycle 1,.cycle 58,.cycle 3,.cycle 52,.exposeCycle 1,.cycle 58,.cycle 7,.cycle
   53,.braid 0 0 0,.cycle 6,.cycle 55,.exposeCycle 1,.cycle 58,.cycle 4,.cycle 45,.braid 0 0
   0,.cycle 14,.cycle 44,.exposeCycle 1,.cycle 58,.cycle 15,.cycle 43,.exposeCycle 1,.cycle
   58,.cycle 16,.cycle 42,.exposeCycle 1,.cycle 58,.cycle 17,.cycle 47,.exposeCycle 1,.cycle
   58,.cycle 12,.cycle 45,.braid 0 0 0,.cycle 14,.cycle 44,.exposeCycle 1,.cycle 58,.cycle
   15,.cycle 43,.exposeCycle 1,.cycle 58,.cycle 16,.cycle 48,.exposeCycle 1,.cycle 58,.cycle
   11,.cycle 47,.exposeCycle 1,.cycle 58,.cycle 12,.cycle 45,.braid 0 0 0,.cycle 14,.cycle
   44,.exposeCycle 1,.cycle 58,.cycle 15,.cycle 49,.exposeCycle 1,.cycle 58,.cycle 10,.cycle
   48,.exposeCycle 1,.cycle 58,.cycle 11,.cycle 47,.exposeCycle 1,.cycle 58,.cycle 12,.cycle
   45,.braid 0 0 0,.cycle 14,.cycle 50,.cancel 0 0,.cycle 7,.cycle 49,.cancel 0 0,.cycle 6,.cycle
   48,.cancel 0 0,.cycle 5,.cycle 47,.cancel 0 0,.cycle 4,.cycle 46,.cancel 0 0,.cycle 3,.cycle
   46,.insert 4 .negative,.cycle 5,.cycle 36,.braid 0 0 0,.cycle 15,.cycle 35,.exposeCycle 1,.cycle
   50,.cycle 16,.cycle 34,.exposeCycle 1,.cycle 50,.cycle 17,.cycle 33,.exposeCycle 1,.cycle
   50,.cycle 18,.cycle 38,.exposeCycle 1,.cycle 50,.cycle 13,.cycle 36,.braid 0 0 0,.cycle
   15,.cycle 35,.exposeCycle 1,.cycle 50,.cycle 16,.cycle 34,.exposeCycle 1,.cycle 50,.cycle
   17,.cycle 39,.exposeCycle 1,.cycle 50,.cycle 12,.cycle 38,.exposeCycle 1,.cycle 50,.cycle
   13,.cycle 36,.braid 0 0 0,.cycle 15,.cycle 35,.exposeCycle 1,.cycle 50,.cycle 16,.cycle
   40,.exposeCycle 1,.cycle 50,.cycle 11,.cycle 39,.exposeCycle 1,.cycle 50,.cycle 12,.cycle
   38,.exposeCycle 1,.cycle 50,.cycle 13,.cycle 36,.braid 0 0 0,.cycle 15,.cycle 41,.cancel 0
   0,.cycle 8,.cycle 40,.cancel 0 0,.cycle 7,.cycle 39,.cancel 0 0,.cycle 6,.cycle 38,.cancel 0
   0,.cycle 5,.cycle 37,.cancel 0 0,.cycle 4,.cycle 37,.insert 4 .negative,.cycle 6,.cycle
   27,.braid 0 0 0,.cycle 16,.cycle 26,.exposeCycle 1,.cycle 42,.cycle 17,.cycle 25,.exposeCycle
   1,.cycle 42,.cycle 18,.cycle 24,.exposeCycle 1,.cycle 42,.cycle 19,.cycle 29,.exposeCycle
   1,.cycle 42,.cycle 14,.cycle 27,.braid 0 0 0,.cycle 16,.cycle 26,.exposeCycle 1,.cycle 42,.cycle
   17,.cycle 25,.exposeCycle 1,.cycle 42,.cycle 18,.cycle 30,.exposeCycle 1,.cycle 42,.cycle
   13,.cycle 29,.exposeCycle 1,.cycle 42,.cycle 14,.cycle 27,.braid 0 0 0,.cycle 16,.cycle
   26,.exposeCycle 1,.cycle 42,.cycle 17,.cycle 31,.exposeCycle 1,.cycle 42,.cycle 12,.cycle
   30,.exposeCycle 1,.cycle 42,.cycle 13,.cycle 29,.exposeCycle 1,.cycle 42,.cycle 14,.cycle
   27,.braid 0 0 0,.cycle 16,.cycle 32,.cancel 0 0,.cycle 9,.cycle 31,.cancel 0 0,.cycle 8,.cycle
   30,.cancel 0 0,.cycle 7,.cycle 29,.cancel 0 0,.cycle 6,.cycle 28,.cancel 0 0,.cycle 5,.cycle
   28,.insert 4 .negative,.cycle 7,.cycle 23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle 24,.braid 0
   0 0,.cycle 11,.cycle 26,.exposeCycle 1,.cycle 34,.cycle 9,.cycle 27,.exposeCycle 1,.cycle
   34,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 34,.cycle 13,.cycle 23,.exposeCycle 1,.cycle
   34,.cycle 12,.cycle 24,.braid 0 0 0,.cycle 11,.cycle 26,.exposeCycle 1,.cycle 34,.cycle 9,.cycle
   17,.braid 0 0 0,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 15,.exposeCycle
   1,.cycle 34,.cycle 20,.cycle 19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 17,.braid 0 0 0,.cycle
   18,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 20,.exposeCycle 1,.cycle 34,.cycle
   15,.cycle 19,.exposeCycle 1,.cycle 34,.cycle 16,.cycle 17,.braid 0 0 0,.cycle 18,.cycle
   21,.cancel 0 0,.cycle 12,.cycle 20,.cancel 0 0,.cycle 11,.cycle 19,.cancel 0 0,.cycle 10,.cycle
   19,.insert 4 .negative,.cycle 12,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle
   13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle
   15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle
   16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.braid 0 0 0,.cycle 14,.cycle 15,.braid 0 0
   0,.cycle 16,.cycle 13,.braid 0 0 0,.cycle 18,.cycle 11,.braid 0 0 0,.cycle 20,.cycle
   13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle
   14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle
   10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 11,.braid 0 0 0,.cycle 20,.cycle 13,.exposeCycle
   1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 9,.exposeCycle
   1,.cycle 30,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 11,.braid 0 0 0,.cycle
   20,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 8,.exposeCycle 1,.cycle 30,.cycle
   23,.cycle 9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 30,.cycle
   21,.cycle 11,.braid 0 0 0,.cycle 20,.cycle 7,.exposeCycle 1,.cycle 30,.cycle 24,.cycle
   6,.exposeCycle 1,.cycle 30,.cycle 25,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle
   9,.exposeCycle 1,.cycle 30,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 7,.exposeCycle
   1,.cycle 30,.cycle 24,.cycle 8,.braid 0 0 0,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 30,.cycle
   21,.cycle 5,.exposeCycle 1,.cycle 30,.cycle 26,.cycle 6,.exposeCycle 1,.cycle 30,.cycle
   25,.cycle 7,.exposeCycle 1,.cycle 30,.cycle 24,.cycle 8,.braid 0 0 0,.cycle 23,.cycle 4,.cancel
   0 0,.cycle 25,.cycle 3,.cancel 0 0,.cycle 24,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0
   0,.cycle 22,.cancel 0 0,.cycle 3,.cycle 4], .trim 20 true, .fixed 4 [.cycle 3,.cycle 16,.cancel
   0 0,.cycle 2,.cycle 15,.cancel 0 0,.cycle 1,.cycle 14,.cancel 0 0,.cycle 14,.insert 3
   .positive,.cycle 2,.cycle 15,.insert 2 .positive,.cycle 3,.cycle 16,.insert 1 .positive,.cycle
   4,.cycle 17,.insert 0 .positive,.cycle 5,.cycle 18,.cycle 17,.braid 0 0 0,.cycle 5,.cycle
   16,.exposeCycle 1,.cycle 21,.cycle 6,.cycle 19,.exposeCycle 1,.cycle 21,.cycle 3,.cycle
   17,.braid 0 0 0,.cycle 5,.cycle 15,.braid 0 0 0,.cycle 7,.cycle 20,.exposeCycle 1,.cycle
   21,.cycle 2,.cycle 19,.exposeCycle 1,.cycle 21,.cycle 3,.cycle 17,.exposeCycle 1,.cycle
   21,.cycle 5,.cycle 18,.exposeCycle 1,.cycle 21,.cycle 4,.cycle 14,.exposeCycle 1,.cycle
   21,.cycle 8,.cycle 13,.exposeCycle 1,.cycle 21,.cycle 9,.cycle 15,.braid 0 0 0,.cycle 7,.cycle
   17,.exposeCycle 1,.cycle 21,.cycle 5,.cycle 14,.exposeCycle 1,.cycle 21,.cycle 8,.cycle
   15,.braid 0 0 0,.cycle 7,.cycle 12,.exposeCycle 1,.cycle 21,.cycle 10,.cycle 13,.braid 0 0
   0,.cycle 9,.cycle 15,.exposeCycle 1,.cycle 21,.cycle 7,.cycle 16,.insert 3 .positive,.cycle
   8,.cycle 17,.insert 2 .positive,.cycle 9,.cycle 18,.insert 1 .positive,.cycle 10,.cycle
   15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle
   14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle 12,.braid 0 0 0,.cycle 16,.cycle 14,.braid 0 0
   0,.cycle 14,.cycle 16,.braid 0 0 0,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle
   13,.exposeCycle 1,.cycle 27,.cycle 15,.cycle 14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle
   15,.insert 3 .positive,.cycle 15,.cycle 16,.insert 2 .positive,.cycle 16,.cycle 17,.insert 1
   .positive,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 33,.cycle 20,.cycle 15,.exposeCycle 1,.cycle
   33,.cycle 19,.cycle 13,.exposeCycle 1,.cycle 33,.cycle 21,.cycle 11,.braid 0 0 0,.cycle
   23,.cycle 13,.braid 0 0 0,.cycle 21,.cycle 15,.braid 0 0 0,.cycle 19,.cycle 14,.exposeCycle
   1,.cycle 33,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 33,.cycle 22,.cycle 13,.exposeCycle
   1,.cycle 33,.cycle 21,.cycle 14,.insert 3 .positive,.cycle 22,.cycle 15,.insert 2
   .positive,.cycle 23,.cycle 16,.insert 1 .positive,.cycle 24,.cycle 13,.exposeCycle 1,.cycle
   39,.cycle 27,.cycle 14,.exposeCycle 1,.cycle 39,.cycle 26,.cycle 12,.exposeCycle 1,.cycle
   39,.cycle 28,.cycle 10,.braid 0 0 0,.cycle 30,.cycle 12,.braid 0 0 0,.cycle 28,.cycle 14,.braid
   0 0 0,.cycle 26,.cycle 13,.exposeCycle 1,.cycle 39,.cycle 27,.cycle 11,.exposeCycle 1,.cycle
   39,.cycle 29,.cycle 12,.exposeCycle 1,.cycle 39,.cycle 28,.cycle 8,.exposeCycle 1,.cycle
   39,.cycle 32,.cycle 9,.exposeCycle 1,.cycle 39,.cycle 31,.cycle 10,.braid 0 0 0,.cycle 30,.cycle
   7,.exposeCycle 1,.cycle 39,.cycle 33,.cycle 8,.braid 0 0 0,.cycle 32,.cycle 10,.exposeCycle
   1,.cycle 39,.cycle 30,.cycle 6,.cancel 0 0,.cycle 32,.cycle 5,.cancel 0 0,.cycle 31,.cycle
   7,.insert 2 .positive,.cycle 31,.cycle 8,.insert 1 .positive,.cycle 32,.cycle 9,.insert 0
   .positive,.cycle 33,.cycle 6,.exposeCycle 1,.cycle 41,.cycle 36,.cycle 7,.braid 0 0 0,.cycle
   35,.cycle 5,.braid 0 0 0,.cycle 37,.cycle 7,.exposeCycle 1,.cycle 41,.cycle 35,.cycle 3,.cancel
   0 0,.cycle 37,.cycle 2,.cancel 0 0,.cycle 36,.cycle 1,.cancel 0 0,.cycle 35,.cancel 0 0,.cycle
   34,.insert 3 .positive,.cycle 2,.cycle 35,.insert 2 .positive,.cycle 3,.cycle 36,.insert 1
   .positive,.cycle 4,.cycle 37,.insert 0 .positive,.cycle 5,.cycle 38,.cycle 37,.cancel 0 0,.cycle
   3,.cycle 40,.insert 2 .positive,.cycle 2,.cycle 41,.insert 1 .positive,.cycle 3,.cycle
   39,.exposeCycle 1,.cycle 43,.cycle 5,.cycle 37,.braid 0 0 0,.cycle 7,.cycle 39,.braid 0 0
   0,.cycle 5,.cycle 38,.exposeCycle 1,.cycle 43,.cycle 6,.cycle 34,.braid 0 0 0,.cycle 10,.cycle
   33,.exposeCycle 1,.cycle 43,.cycle 11,.cycle 36,.exposeCycle 1,.cycle 43,.cycle 8,.cycle
   34,.braid 0 0 0,.cycle 10,.cycle 32,.braid 0 0 0,.cycle 12,.cycle 37,.exposeCycle 1,.cycle
   43,.cycle 7,.cycle 36,.exposeCycle 1,.cycle 43,.cycle 8,.cycle 34,.exposeCycle 1,.cycle
   43,.cycle 10,.cycle 35,.exposeCycle 1,.cycle 43,.cycle 9,.cycle 31,.cancel 0 0,.cycle 11,.cycle
   30,.cancel 0 0,.cycle 10,.cycle 29,.cancel 0 0,.cycle 9,.cycle 24,.cancel 0 0,.cycle 12,.cycle
   23,.cancel 0 0,.cycle 11,.cycle 22,.cancel 0 0,.cycle 10,.cycle 17,.cancel 0 0,.cycle 13,.cycle
   16,.cancel 0 0,.cycle 12,.cycle 15,.cancel 0 0,.cycle 11,.cycle 10,.exposeCycle 1,.cycle
   25,.cycle 16,.cycle 11,.braid 0 0 0,.cycle 15,.cycle 13,.exposeCycle 1,.cycle 25,.cycle
   13,.cycle 9,.braid 0 0 0,.cycle 17,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle
   12,.exposeCycle 1,.cycle 25,.cycle 14,.cycle 8,.braid 0 0 0,.cycle 18,.cycle 7,.exposeCycle
   1,.cycle 25,.cycle 19,.cycle 6,.exposeCycle 1,.cycle 25,.cycle 20,.cycle 5,.exposeCycle 1,.cycle
   25,.cycle 21,.cycle 10,.exposeCycle 1,.cycle 25,.cycle 16,.cycle 8,.braid 0 0 0,.cycle 18,.cycle
   7,.exposeCycle 1,.cycle 25,.cycle 19,.cycle 11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle
   10,.exposeCycle 1,.cycle 25,.cycle 16,.cycle 8,.braid 0 0 0,.cycle 18,.cycle 6,.braid 0 0
   0,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 25,.cycle 18,.cycle 4,.braid 0 0 0,.cycle 22,.cycle
   6,.exposeCycle 1,.cycle 25,.cycle 20,.cycle 7,.exposeCycle 1,.cycle 25,.cycle 19,.cycle
   3,.cancel 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 20,.cycle 1,.cancel 0 0,.cycle 19,.cancel 0
   0], .fixed 4 [.cycle 9,.exposeCycle 1,.cycle 17,.cycle 1,.exposeCycle 1,.cycle 17,.cycle
   17,.cycle 2,.exposeCycle 1,.cycle 17,.cycle 16], .fixed 4 [.cycle 3,.exposeCycle 1,.cycle
   17,.cycle 1,.braid 0 0 0,.cycle 17,.cycle 3,.cancel 0 0,.cycle 13,.cycle 3,.insert 1
   .negative,.cycle 15,.cycle 4,.insert 2 .negative,.cycle 16], .fixed 4 [.cycle 16,.exposeCycle
   1,.cycle 19,.cycle 1,.exposeCycle 1,.cycle 19,.cycle 19,.cycle 2,.exposeCycle 1,.cycle 19,.cycle
   18], .fixed 4 [.cycle 3,.exposeCycle 1,.cycle 19,.cycle 1,.braid 0 0 0,.cycle 19,.cycle
   3,.cancel 0 0,.cycle 15,.cycle 3,.insert 1 .negative,.cycle 17,.cycle 4,.insert 2
   .negative,.cycle 18], .fixed 4 [.cycle 18,.exposeCycle 1,.cycle 21,.cycle 1,.exposeCycle
   1,.cycle 21,.cycle 21,.cycle 2,.exposeCycle 1,.cycle 21,.cycle 20], .fixed 4 [.cycle
   3,.exposeCycle 1,.cycle 21,.cycle 1,.braid 0 0 0,.cycle 21,.cycle 3,.cancel 0 0,.cycle 17,.cycle
   3,.insert 1 .negative,.cycle 19,.cycle 4,.insert 2 .negative,.cycle 20], .fixed 4 [.cycle 3],
   .trim 23 true, .fixed 3 [.cycle 2,.cycle 20,.cancel 0 0,.cycle 1,.cycle 19,.cancel 0 0], .fixed
   3 [.cycle 9,.cycle 4,.cancel 0 0,.cycle 13], .fixed 3 [.cycle 17,.insert 0 .negative,.cycle
   2,.cycle 18,.insert 1 .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle 20,.cycle
   17,.braid 0 0 0,.cycle 6,.cycle 19,.cancel 0 0,.cycle 2,.cycle 18,.cancel 0 0,.cycle 1,.cycle
   18,.insert 1 .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle 14,.braid 0 0
   0,.cycle 9,.cycle 16,.cancel 0 0,.cycle 5,.cycle 15,.cancel 0 0,.cycle 4,.cycle 15,.insert 1
   .negative,.cycle 6,.cycle 16,.insert 2 .negative,.cycle 7,.cycle 11,.braid 0 0 0,.cycle
   12,.cycle 13,.cancel 0 0,.cycle 8,.cycle 12,.cancel 0 0,.cycle 7,.cycle 12,.insert 1
   .negative,.cycle 9,.cycle 13,.insert 2 .negative,.cycle 10,.cycle 10,.exposeCycle 1,.cycle
   22,.cycle 13,.cycle 11,.braid 0 0 0,.cycle 12,.cycle 9,.braid 0 0 0,.cycle 14,.cycle
   11,.exposeCycle 1,.cycle 22,.cycle 12,.cycle 8,.exposeCycle 1,.cycle 22,.cycle 15,.cycle
   9,.braid 0 0 0,.cycle 14,.cycle 7,.braid 0 0 0,.cycle 16,.cycle 9,.exposeCycle 1,.cycle
   22,.cycle 14,.cycle 4,.braid 0 0 0,.cycle 19,.cycle 6,.cancel 0 0,.cycle 15,.cycle 6,.insert 2
   .negative,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.cycle 4,.braid 0 0 0,.cycle
   19,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0], .fixed 3 [.cycle
   8,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 11,.cycle 10,.braid
   0 0 0,.cycle 7,.cycle 2,.cancel 0 0,.cycle 13,.cycle 3,.cancel 0 0,.cycle 10,.cycle 1], .flype 0
   3 6 false, .fixed 3 [.cycle 12,.cycle 6,.insert 1 .positive,.cycle 9,.cycle 9,.insert 1
   .positive,.cycle 8,.braid 0 0 0,.cycle 4,.braid 0 0 0,.cycle 13,.cycle 7,.braid 0 0 0,.cycle
   10,.cycle 10,.braid 0 0 0,.cycle 7], .fixed 3 [.cycle 17,.insert 2 .positive,.cycle 2,.cycle
   18,.insert 1 .positive,.cycle 3,.cycle 19,.insert 0 .positive,.cycle 4,.cycle 20,.cycle
   19,.braid 0 0 0,.cycle 4,.cycle 18,.exposeCycle 1,.cycle 22,.cycle 5,.cycle 21,.exposeCycle
   1,.cycle 22,.cycle 2,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 17,.braid 0 0 0,.cycle 6,.cycle
   19,.exposeCycle 1,.cycle 22,.cycle 4,.cycle 16,.exposeCycle 1,.cycle 22,.cycle 7,.cycle
   17,.braid 0 0 0,.cycle 6,.cycle 15,.cancel 0 0,.cycle 6,.cycle 17,.insert 1 .positive,.cycle
   6,.cycle 15,.braid 0 0 0,.cycle 8,.cycle 12,.cancel 0 0,.cycle 9,.cycle 14,.insert 1
   .positive,.cycle 9,.cycle 12,.braid 0 0 0,.cycle 11,.cycle 9,.cancel 0 0,.cycle 12,.cycle
   11,.insert 1 .positive,.cycle 12,.cycle 9,.braid 0 0 0,.cycle 14,.cycle 6,.braid 0 0 0,.cycle
   17,.cycle 8,.exposeCycle 1,.cycle 22,.cycle 15,.cycle 5,.cancel 0 0,.cycle 16,.cycle 4,.cancel 0
   0,.cycle 15,.cycle 5,.insert 1 .positive,.cycle 16,.cycle 6,.insert 0 .positive,.cycle 17,.cycle
   4,.braid 0 0 0,.cycle 19,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0
   0], .fixed 3 [.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 16,.cycle 15,.cycle 4,.insert 1
   .positive,.cycle 15,.cycle 5,.insert 0 .positive,.cycle 16,.cycle 3,.braid 0 0 0,.cycle
   18,.cycle 1,.braid 0 0 0,.cycle 20,.cycle 3,.exposeCycle 1,.cycle 20,.cycle 18,.exposeCycle
   1,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 20], .fixed 3 [.cycle 5,.cycle 2,.cancel 0 0,.cycle
   17,.cycle 1,.cancel 0 0,.cycle 16,.cancel 0 0], .fixed 3 [.cycle 7,.cycle 2,.cancel 0 0,.cycle
   11,.cycle 1,.cancel 0 0,.cycle 10,.exposeCycle 1,.cycle 10]]

private def replay35 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 1 1 1, .cycle 8, .exposeCycle 5], .flype 0 2 3 true, .fixed 5 [.braid
   0 0 0, .cycle 6, .braid 1 1 5, .cycle 10, .braid 1 1 1, .cycle 2, .braid 1 1 7], .trim 1 true]

private def replay36 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6], .flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 1,
   .exposeCycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 12, .exposeCycle 1, .braid 0 0
   5], .trim 1 true]

private def replay37 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 11,
   .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11, .braid 0 0 0], .flype
   11 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 12, .braid 1 1 1, .cycle 2, .exposeCycle 4, .braid 1
   4 6], .trim 1 false]

private def replay38 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10,.cycle 2,.insert 3 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 2,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 1,.braid 0 0 0,.cycle
   2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 4,.insert 1 .positive,.cycle 13,.cycle 5,.insert 0
   .positive,.cycle 14,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18,.cycle
   3,.exposeCycle 1,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18,
   .cycle 8,.exposeCycle 1,.cycle 18, .cycle 1,.exposeCycle 1,.cycle 18, .cycle 1,.insert 2
   .negative, .cycle 16,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle 1,.exposeCycle 1,.cycle
   20,.cycle 20,.exposeCycle 1,.cycle 20, .cycle 1,.cycle 2,.exposeCycle 1,.cycle 20,.cycle
   19,.cycle 1,.exposeCycle 1,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 20, .cycle 1,.braid 0 0
   0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle 4,.insert 1 .positive,.cycle 19,.cycle
   5,.insert 0 .positive,.cycle 20,.cycle 3,.braid 0 0 0,.cycle 22,.cycle 1,.braid 0 0 0,.cycle
   24,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.exposeCycle 1,.cycle 24,.cycle 1,.braid 0 0
   0,.cycle 24, .cycle 25,.insert 0 .negative,.cycle 2,.cycle 26,.insert 1 .negative,.cycle
   3,.cycle 27,.insert 2 .negative,.cycle 4,.cycle 28,.insert 3 .negative,.cycle 5,.cycle
   29,.insert 4 .negative,.cycle 6,.cycle 30,.cycle 29,.exposeCycle 1,.cycle 34,.cycle 6,.cycle
   30,.exposeCycle 1,.cycle 34,.cycle 5,.cycle 31,.braid 0 0 0,.cycle 4,.cycle 33,.exposeCycle
   1,.cycle 34,.cycle 2,.cycle 28,.exposeCycle 1,.cycle 34,.cycle 7,.cycle 29,.exposeCycle 1,.cycle
   34,.cycle 6,.cycle 30,.braid 0 0 0,.cycle 5,.cycle 32,.exposeCycle 1,.cycle 34,.cycle 3,.cycle
   24,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle 26,.exposeCycle
   1,.cycle 34,.cycle 9,.cycle 24,.braid 0 0 0,.cycle 11,.cycle 27,.cancel 0 0,.cycle 6,.cycle
   26,.cancel 0 0,.cycle 5,.cycle 25,.cancel 0 0,.cycle 4,.cycle 25,.insert 2 .negative,.cycle
   6,.cycle 26,.insert 3 .negative,.cycle 7,.cycle 27,.insert 4 .negative,.cycle 8,.cycle
   22,.cancel 0 0,.cycle 11,.cycle 22,.insert 0 .negative,.cycle 13,.cycle 23,.insert 1
   .negative,.cycle 14,.cycle 24,.insert 2 .negative,.cycle 15,.cycle 25,.insert 3 .negative,.cycle
   16,.cycle 26,.insert 4 .negative,.cycle 17,.cycle 21,.cancel 0 0,.cycle 20,.cycle 21,.insert 0
   .negative,.cycle 22,.cycle 22,.insert 1 .negative,.cycle 23,.cycle 23,.insert 2 .negative,.cycle
   24,.cycle 24,.insert 3 .negative,.cycle 25,.cycle 25,.insert 4 .negative,.cycle 26,.cycle
   20,.cancel 0 0,.cycle 29,.cycle 20,.insert 0 .negative,.cycle 31,.cycle 21,.insert 1
   .negative,.cycle 32,.cycle 22,.insert 2 .negative,.cycle 33,.cycle 23,.insert 3 .negative,.cycle
   34,.cycle 24,.insert 4 .negative,.cycle 35,.cycle 19,.exposeCycle 1,.cycle 58,.cycle 40,.cycle
   18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle 20,.exposeCycle 1,.cycle 58,.cycle 39,.cycle
   21,.exposeCycle 1,.cycle 58,.cycle 38,.cycle 22,.braid 0 0 0,.cycle 37,.cycle 19,.exposeCycle
   1,.cycle 58,.cycle 40,.cycle 20,.braid 0 0 0,.cycle 39,.cycle 22,.exposeCycle 1,.cycle 58,.cycle
   37,.cycle 17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle 18,.exposeCycle 1,.cycle 58,.cycle
   41,.cycle 19,.exposeCycle 1,.cycle 58,.cycle 40,.cycle 20,.braid 0 0 0,.cycle 39,.cycle
   16,.exposeCycle 1,.cycle 58,.cycle 43,.cycle 17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle
   18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle 19,.braid 0 0 0,.cycle 40,.cycle 15,.exposeCycle
   1,.cycle 58,.cycle 44,.cycle 16,.braid 0 0 0,.cycle 43,.cycle 14,.braid 0 0 0,.cycle 45,.cycle
   13,.exposeCycle 1,.cycle 58,.cycle 46,.cycle 18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle
   19,.exposeCycle 1,.cycle 58,.cycle 40,.cycle 16,.exposeCycle 1,.cycle 58,.cycle 43,.cycle
   17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle 18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle
   14,.braid 0 0 0,.cycle 45,.cycle 16,.exposeCycle 1,.cycle 58,.cycle 43,.cycle 17,.exposeCycle
   1,.cycle 58,.cycle 42,.cycle 10,.braid 0 0 0,.cycle 49,.cycle 12,.cancel 0 0,.cycle 45,.cycle
   12,.insert 2 .negative,.cycle 47,.cycle 13,.insert 3 .negative,.cycle 48,.cycle 14,.insert 4
   .negative,.cycle 49,.cycle 6,.braid 0 0 0,.cycle 57,.cycle 5,.exposeCycle 1,.cycle 62,.cycle
   58,.cycle 8,.exposeCycle 1,.cycle 62,.cycle 55,.cycle 6,.braid 0 0 0,.cycle 57,.cycle 9,.cancel
   0 0,.cycle 52,.cycle 8,.cancel 0 0,.cycle 51,.cycle 8,.insert 3 .negative,.cycle 53,.cycle
   9,.insert 4 .negative,.cycle 54,.cycle 4,.cancel 0 0,.cycle 57,.cycle 3,.cancel 0 0,.cycle
   56,.cycle 2,.cancel 0 0,.cycle 55,.cycle 1,.cancel 0 0,.cycle 54,.cancel 0 0,.cycle 53,.insert 0
   .negative,.cycle 2,.cycle 54,.insert 1 .negative,.cycle 3,.cycle 55,.insert 2 .negative,.cycle
   4,.cycle 56,.insert 3 .negative,.cycle 5,.cycle 57,.insert 4 .negative,.cycle 6,.cycle 58,.cycle
   57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle 58,.braid 0 0 0,.cycle 5,.cycle 60,.exposeCycle
   1,.cycle 62,.cycle 3,.cycle 61,.exposeCycle 1,.cycle 62,.cycle 2,.cycle 56,.exposeCycle 1,.cycle
   62,.cycle 7,.cycle 57,.braid 0 0 0,.cycle 6,.cycle 59,.exposeCycle 1,.cycle 62,.cycle 4,.cycle
   60,.exposeCycle 1,.cycle 62,.cycle 3,.cycle 55,.exposeCycle 1,.cycle 62,.cycle 8,.cycle
   54,.exposeCycle 1,.cycle 62,.cycle 9,.cycle 53,.exposeCycle 1,.cycle 62,.cycle 10,.cycle
   56,.exposeCycle 1,.cycle 62,.cycle 7,.cycle 55,.exposeCycle 1,.cycle 62,.cycle 8,.cycle
   57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle 58,.braid 0 0 0,.cycle 5,.cycle 56,.braid 0 0
   0,.cycle 7,.cycle 58,.exposeCycle 1,.cycle 62,.cycle 5,.cycle 54,.braid 0 0 0,.cycle 9,.cycle
   56,.exposeCycle 1,.cycle 62,.cycle 7,.cycle 57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle
   52,.exposeCycle 1,.cycle 62,.cycle 11,.cycle 53,.exposeCycle 1,.cycle 62,.cycle 10,.cycle
   54,.braid 0 0 0,.cycle 9,.cycle 56,.exposeCycle 1,.cycle 62,.cycle 7,.cycle 51,.exposeCycle
   1,.cycle 62,.cycle 12,.cycle 52,.exposeCycle 1,.cycle 62,.cycle 11,.cycle 53,.exposeCycle
   1,.cycle 62,.cycle 10,.cycle 54,.braid 0 0 0,.cycle 9,.cycle 45,.braid 0 0 0,.cycle 18,.cycle
   44,.exposeCycle 1,.cycle 62,.cycle 19,.cycle 43,.exposeCycle 1,.cycle 62,.cycle 20,.cycle
   42,.exposeCycle 1,.cycle 62,.cycle 21,.cycle 47,.exposeCycle 1,.cycle 62,.cycle 16,.cycle
   45,.braid 0 0 0,.cycle 18,.cycle 44,.exposeCycle 1,.cycle 62,.cycle 19,.cycle 43,.exposeCycle
   1,.cycle 62,.cycle 20,.cycle 48,.exposeCycle 1,.cycle 62,.cycle 15,.cycle 47,.exposeCycle
   1,.cycle 62,.cycle 16,.cycle 45,.braid 0 0 0,.cycle 18,.cycle 44,.exposeCycle 1,.cycle 62,.cycle
   19,.cycle 49,.exposeCycle 1,.cycle 62,.cycle 14,.cycle 48,.exposeCycle 1,.cycle 62,.cycle
   15,.cycle 47,.exposeCycle 1,.cycle 62,.cycle 16,.cycle 45,.braid 0 0 0,.cycle 18,.cycle
   50,.cancel 0 0,.cycle 11,.cycle 49,.cancel 0 0,.cycle 10,.cycle 48,.cancel 0 0,.cycle 9,.cycle
   47,.cancel 0 0,.cycle 8,.cycle 46,.cancel 0 0,.cycle 7,.cycle 46,.insert 4 .negative,.cycle
   9,.cycle 36,.braid 0 0 0,.cycle 19,.cycle 35,.exposeCycle 1,.cycle 54,.cycle 20,.cycle
   34,.exposeCycle 1,.cycle 54,.cycle 21,.cycle 33,.exposeCycle 1,.cycle 54,.cycle 22,.cycle
   38,.exposeCycle 1,.cycle 54,.cycle 17,.cycle 36,.braid 0 0 0,.cycle 19,.cycle 35,.exposeCycle
   1,.cycle 54,.cycle 20,.cycle 34,.exposeCycle 1,.cycle 54,.cycle 21,.cycle 39,.exposeCycle
   1,.cycle 54,.cycle 16,.cycle 38,.exposeCycle 1,.cycle 54,.cycle 17,.cycle 36,.braid 0 0 0,.cycle
   19,.cycle 35,.exposeCycle 1,.cycle 54,.cycle 20,.cycle 40,.exposeCycle 1,.cycle 54,.cycle
   15,.cycle 39,.exposeCycle 1,.cycle 54,.cycle 16,.cycle 38,.exposeCycle 1,.cycle 54,.cycle
   17,.cycle 36,.braid 0 0 0,.cycle 19,.cycle 41,.cancel 0 0,.cycle 12,.cycle 40,.cancel 0 0,.cycle
   11,.cycle 39,.cancel 0 0,.cycle 10,.cycle 38,.cancel 0 0,.cycle 9,.cycle 37,.cancel 0 0,.cycle
   8,.cycle 37,.insert 4 .negative,.cycle 10,.cycle 27,.braid 0 0 0,.cycle 20,.cycle
   26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 25,.exposeCycle 1,.cycle 46,.cycle 22,.cycle
   24,.exposeCycle 1,.cycle 46,.cycle 23,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle
   27,.braid 0 0 0,.cycle 20,.cycle 26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 25,.exposeCycle
   1,.cycle 46,.cycle 22,.cycle 30,.exposeCycle 1,.cycle 46,.cycle 17,.cycle 29,.exposeCycle
   1,.cycle 46,.cycle 18,.cycle 27,.braid 0 0 0,.cycle 20,.cycle 26,.exposeCycle 1,.cycle 46,.cycle
   21,.cycle 31,.exposeCycle 1,.cycle 46,.cycle 16,.cycle 30,.exposeCycle 1,.cycle 46,.cycle
   17,.cycle 29,.exposeCycle 1,.cycle 46,.cycle 18,.cycle 27,.braid 0 0 0,.cycle 20,.cycle
   32,.cancel 0 0,.cycle 13,.cycle 31,.cancel 0 0,.cycle 12,.cycle 30,.cancel 0 0,.cycle 11,.cycle
   29,.cancel 0 0,.cycle 10,.cycle 28,.cancel 0 0,.cycle 9,.cycle 28,.insert 4 .negative,.cycle
   11,.cycle 23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 22,.exposeCycle 1,.cycle 38,.cycle
   17,.cycle 21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 24,.exposeCycle 1,.cycle 38,.cycle
   15,.cycle 25,.braid 0 0 0,.cycle 14,.cycle 23,.braid 0 0 0,.cycle 16,.cycle 27,.exposeCycle
   1,.cycle 38,.cycle 12,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle 26,.exposeCycle
   1,.cycle 38,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 38,.cycle 17,.cycle 23,.braid 0 0 0,.cycle
   16,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle 20,.exposeCycle 1,.cycle 38,.cycle
   19,.cycle 21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 22,.braid 0 0 0,.cycle 17,.cycle
   24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 17,.braid 0 0 0,.cycle 22,.cycle 19,.cancel 0
   0,.cycle 18,.cycle 19,.insert 2 .negative,.cycle 20,.cycle 20,.insert 3 .negative,.cycle
   21,.cycle 21,.insert 4 .negative,.cycle 22,.cycle 16,.exposeCycle 1,.cycle 42,.cycle 27,.cycle
   15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 14,.exposeCycle 1,.cycle 42,.cycle 29,.cycle
   17,.exposeCycle 1,.cycle 42,.cycle 26,.cycle 16,.exposeCycle 1,.cycle 42,.cycle 27,.cycle
   18,.exposeCycle 1,.cycle 42,.cycle 25,.cycle 19,.braid 0 0 0,.cycle 24,.cycle 17,.braid 0 0
   0,.cycle 26,.cycle 15,.braid 0 0 0,.cycle 28,.cycle 13,.braid 0 0 0,.cycle 30,.cycle
   15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 17,.exposeCycle 1,.cycle 42,.cycle 26,.cycle
   19,.exposeCycle 1,.cycle 42,.cycle 24,.cycle 18,.exposeCycle 1,.cycle 42,.cycle 25,.cycle
   16,.exposeCycle 1,.cycle 42,.cycle 27,.cycle 17,.exposeCycle 1,.cycle 42,.cycle 26,.cycle
   12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle 13,.braid 0 0 0,.cycle 30,.cycle 15,.exposeCycle
   1,.cycle 42,.cycle 28,.cycle 16,.exposeCycle 1,.cycle 42,.cycle 27,.cycle 11,.exposeCycle
   1,.cycle 42,.cycle 32,.cycle 12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle 13,.braid 0 0 0,.cycle
   30,.cycle 15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 10,.exposeCycle 1,.cycle 42,.cycle
   33,.cycle 11,.exposeCycle 1,.cycle 42,.cycle 32,.cycle 12,.exposeCycle 1,.cycle 42,.cycle
   31,.cycle 13,.braid 0 0 0,.cycle 30,.cycle 9,.exposeCycle 1,.cycle 42,.cycle 34,.cycle
   8,.exposeCycle 1,.cycle 42,.cycle 35,.cycle 7,.exposeCycle 1,.cycle 42,.cycle 36,.cycle
   10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 9,.exposeCycle 1,.cycle 42,.cycle 34,.cycle
   11,.exposeCycle 1,.cycle 42,.cycle 32,.cycle 12,.braid 0 0 0,.cycle 31,.cycle 10,.braid 0 0
   0,.cycle 33,.cycle 12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle 8,.braid 0 0 0,.cycle 35,.cycle
   10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 11,.exposeCycle 1,.cycle 42,.cycle 32,.cycle
   6,.exposeCycle 1,.cycle 42,.cycle 37,.cycle 7,.exposeCycle 1,.cycle 42,.cycle 36,.cycle 8,.braid
   0 0 0,.cycle 35,.cycle 10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 5,.exposeCycle 1,.cycle
   42,.cycle 38,.cycle 6,.exposeCycle 1,.cycle 42,.cycle 37,.cycle 7,.exposeCycle 1,.cycle
   42,.cycle 36,.cycle 8,.braid 0 0 0,.cycle 35,.cycle 4,.cancel 0 0,.cycle 37,.cycle 3,.cancel 0
   0,.cycle 36,.cycle 2,.cancel 0 0,.cycle 35,.cycle 1,.cancel 0 0,.cycle 34,.cancel 0 0,.cycle
   5,.cycle 4], .trim 32 true, .fixed 4 [.cycle 3,.cycle 28,.cancel 0 0,.cycle 2,.cycle 27,.cancel
   0 0,.cycle 1,.cycle 26,.cancel 0 0,.cycle 26,.insert 3 .positive,.cycle 2,.cycle 27,.insert 2
   .positive,.cycle 3,.cycle 28,.insert 1 .positive,.cycle 4,.cycle 29,.insert 0 .positive,.cycle
   5,.cycle 30,.cycle 29,.braid 0 0 0,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle
   27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle
   31,.exposeCycle 1,.cycle 33,.cycle 3,.cycle 29,.braid 0 0 0,.cycle 5,.cycle 28,.exposeCycle
   1,.cycle 33,.cycle 6,.cycle 32,.exposeCycle 1,.cycle 33,.cycle 2,.cycle 31,.exposeCycle 1,.cycle
   33,.cycle 3,.cycle 29,.braid 0 0 0,.cycle 5,.cycle 27,.braid 0 0 0,.cycle 7,.cycle
   29,.exposeCycle 1,.cycle 33,.cycle 5,.cycle 25,.braid 0 0 0,.cycle 9,.cycle 27,.exposeCycle
   1,.cycle 33,.cycle 7,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle 24,.exposeCycle 1,.cycle
   33,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle 26,.braid 0 0 0,.cycle 8,.cycle
   23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle
   25,.braid 0 0 0,.cycle 9,.cycle 22,.braid 0 0 0,.cycle 12,.cycle 21,.exposeCycle 1,.cycle
   33,.cycle 13,.cycle 20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle 19,.exposeCycle 1,.cycle
   33,.cycle 15,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle 22,.braid 0 0 0,.cycle
   12,.cycle 21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle 25,.exposeCycle 1,.cycle 33,.cycle
   9,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 12,.cycle 20,.braid
   0 0 0,.cycle 14,.cycle 22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 18,.braid 0 0 0,.cycle
   16,.cycle 20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle 21,.exposeCycle 1,.cycle 33,.cycle
   13,.cycle 22,.insert 3 .positive,.cycle 14,.cycle 23,.insert 2 .positive,.cycle 15,.cycle
   24,.insert 1 .positive,.cycle 16,.cycle 21,.exposeCycle 1,.cycle 39,.cycle 19,.cycle
   22,.exposeCycle 1,.cycle 39,.cycle 18,.cycle 20,.exposeCycle 1,.cycle 39,.cycle 20,.cycle
   18,.braid 0 0 0,.cycle 22,.cycle 20,.braid 0 0 0,.cycle 20,.cycle 22,.braid 0 0 0,.cycle
   18,.cycle 21,.exposeCycle 1,.cycle 39,.cycle 19,.cycle 19,.exposeCycle 1,.cycle 39,.cycle
   21,.cycle 20,.exposeCycle 1,.cycle 39,.cycle 20,.cycle 21,.insert 3 .positive,.cycle 21,.cycle
   22,.insert 2 .positive,.cycle 22,.cycle 23,.insert 1 .positive,.cycle 23,.cycle 20,.exposeCycle
   1,.cycle 45,.cycle 26,.cycle 21,.exposeCycle 1,.cycle 45,.cycle 25,.cycle 19,.exposeCycle
   1,.cycle 45,.cycle 27,.cycle 17,.braid 0 0 0,.cycle 29,.cycle 19,.braid 0 0 0,.cycle 27,.cycle
   21,.braid 0 0 0,.cycle 25,.cycle 20,.exposeCycle 1,.cycle 45,.cycle 26,.cycle 18,.exposeCycle
   1,.cycle 45,.cycle 28,.cycle 19,.exposeCycle 1,.cycle 45,.cycle 27,.cycle 20,.insert 3
   .positive,.cycle 28,.cycle 21,.insert 2 .positive,.cycle 29,.cycle 22,.insert 1 .positive,.cycle
   30,.cycle 19,.exposeCycle 1,.cycle 51,.cycle 33,.cycle 20,.exposeCycle 1,.cycle 51,.cycle
   32,.cycle 18,.exposeCycle 1,.cycle 51,.cycle 34,.cycle 16,.braid 0 0 0,.cycle 36,.cycle
   18,.braid 0 0 0,.cycle 34,.cycle 20,.braid 0 0 0,.cycle 32,.cycle 19,.exposeCycle 1,.cycle
   51,.cycle 33,.cycle 17,.exposeCycle 1,.cycle 51,.cycle 35,.cycle 18,.exposeCycle 1,.cycle
   51,.cycle 34,.cycle 14,.exposeCycle 1,.cycle 51,.cycle 38,.cycle 13,.exposeCycle 1,.cycle
   51,.cycle 39,.cycle 15,.braid 0 0 0,.cycle 37,.cycle 17,.exposeCycle 1,.cycle 51,.cycle
   35,.cycle 14,.exposeCycle 1,.cycle 51,.cycle 38,.cycle 15,.braid 0 0 0,.cycle 37,.cycle
   12,.exposeCycle 1,.cycle 51,.cycle 40,.cycle 13,.braid 0 0 0,.cycle 39,.cycle 15,.exposeCycle
   1,.cycle 51,.cycle 37,.cycle 11,.exposeCycle 1,.cycle 51,.cycle 41,.cycle 12,.braid 0 0 0,.cycle
   40,.cycle 14,.exposeCycle 1,.cycle 51,.cycle 38,.cycle 10,.cancel 0 0,.cycle 40,.cycle 9,.cancel
   0 0,.cycle 39,.cycle 8,.cancel 0 0,.cycle 38,.cycle 7,.cancel 0 0,.cycle 37,.cycle 7,.insert 0
   .positive,.cycle 39,.cycle 3,.cancel 0 0,.cycle 41,.cycle 2,.cancel 0 0,.cycle 40,.cycle
   1,.cancel 0 0,.cycle 39,.cancel 0 0,.cycle 38,.insert 3 .positive,.cycle 2,.cycle 39,.insert 2
   .positive,.cycle 3,.cycle 40,.insert 1 .positive,.cycle 4,.cycle 41,.insert 0 .positive,.cycle
   5,.cycle 42,.cycle 41,.cancel 0 0,.cycle 3,.cycle 40,.cancel 0 0,.cycle 2,.cycle 39,.cancel 0
   0,.cycle 1,.cycle 40,.insert 1 .positive,.cycle 2,.cycle 41,.insert 0 .positive,.cycle 3,.cycle
   39,.braid 0 0 0,.cycle 5,.cycle 36,.exposeCycle 1,.cycle 43,.cycle 8,.cycle 37,.braid 0 0
   0,.cycle 7,.cycle 39,.exposeCycle 1,.cycle 43,.cycle 5,.cycle 35,.exposeCycle 1,.cycle 43,.cycle
   9,.cycle 36,.braid 0 0 0,.cycle 8,.cycle 38,.exposeCycle 1,.cycle 43,.cycle 6,.cycle 34,.cancel
   0 0,.cycle 8,.cycle 33,.cancel 0 0,.cycle 7,.cycle 35,.insert 1 .positive,.cycle 7,.cycle
   33,.braid 0 0 0,.cycle 9,.cycle 29,.cancel 0 0,.cycle 11,.cycle 28,.cancel 0 0,.cycle 10,.cycle
   27,.cancel 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 12,.cycle 21,.cancel 0 0,.cycle 11,.cycle
   20,.cancel 0 0,.cycle 10,.cycle 15,.cancel 0 0,.cycle 13,.cycle 14,.cancel 0 0,.cycle 12,.cycle
   13,.cancel 0 0,.cycle 11,.cycle 8,.braid 0 0 0,.cycle 16,.cycle 7,.exposeCycle 1,.cycle
   23,.cycle 17,.cycle 10,.exposeCycle 1,.cycle 23,.cycle 14,.cycle 8,.braid 0 0 0,.cycle 16,.cycle
   6,.braid 0 0 0,.cycle 18,.cycle 11,.exposeCycle 1,.cycle 23,.cycle 13,.cycle 10,.exposeCycle
   1,.cycle 23,.cycle 14,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 9,.exposeCycle 1,.cycle
   23,.cycle 15,.cycle 5,.braid 0 0 0,.cycle 19,.cycle 7,.exposeCycle 1,.cycle 23,.cycle 17,.cycle
   8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 4,.exposeCycle 1,.cycle 23,.cycle 20,.cycle
   5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle 6,.braid 0 0 0,.cycle 18,.cycle 3,.cancel 0 0,.cycle
   19,.cycle 2,.cancel 0 0,.cycle 18,.cycle 1,.cancel 0 0,.cycle 17,.cancel 0 0], .fixed 4 [.cycle
   7,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12], .fixed 4 [.cycle 1,.exposeCycle 1,.cycle 13],
   .fixed 4 [.cycle 1,.exposeCycle 1,.cycle 13], .fixed 4 [.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0
   0,.cycle 10]]

private def replay39 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 9, .braid 4 4 4, .cycle 6, .braid 0 1 2,
   .cycle 1, .braid 0 0 2, .cycle 6, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 11, .cancel 0 1]]

private def replay40 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 1, .exposeCycle 2,
   .exposeCycle 2, .cycle 1, .braid 0 0 4, .cycle 12, .exposeCycle 1, .braid 0 0 5], .trim 1 true]

private def replay41 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 7, .braid 5 5 5], .trim 1 true]

private def replay42 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 1,.braid 0 0
   0,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 4,.insert 1 .positive,.cycle 13,.cycle
   5,.insert 0 .positive,.cycle 14,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 1,.braid 0 0 0,.cycle
   18,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0
   0,.cycle 18, .cycle 8,.exposeCycle 1,.cycle 18, .cycle 1,.insert 2 .negative, .cycle 17,.cycle
   2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle 1,.exposeCycle 1,.cycle 20,.cycle 20,.exposeCycle
   1,.cycle 20, .cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 20,.cycle 19,.cycle 4,.insert
   1 .positive,.cycle 19,.cycle 5,.insert 0 .positive,.cycle 20,.cycle 3,.braid 0 0 0,.cycle
   22,.cycle 1,.braid 0 0 0,.cycle 24,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.exposeCycle
   1,.cycle 24,.cycle 1,.braid 0 0 0,.cycle 24, .cycle 25,.insert 0 .negative,.cycle 2,.cycle
   26,.insert 1 .negative,.cycle 3,.cycle 27,.insert 2 .negative,.cycle 4,.cycle 28,.insert 3
   .negative,.cycle 5,.cycle 29,.insert 4 .negative,.cycle 6,.cycle 30,.cycle 29,.exposeCycle
   1,.cycle 34,.cycle 6,.cycle 30,.exposeCycle 1,.cycle 34,.cycle 5,.cycle 31,.braid 0 0 0,.cycle
   4,.cycle 33,.exposeCycle 1,.cycle 34,.cycle 2,.cycle 25,.braid 0 0 0,.cycle 10,.cycle
   24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle 27,.exposeCycle 1,.cycle 34,.cycle 8,.cycle
   25,.braid 0 0 0,.cycle 10,.cycle 28,.cancel 0 0,.cycle 5,.cycle 27,.cancel 0 0,.cycle 4,.cycle
   27,.insert 3 .negative,.cycle 6,.cycle 28,.insert 4 .negative,.cycle 7,.cycle 23,.cancel 0
   0,.cycle 10,.cycle 23,.insert 0 .negative,.cycle 12,.cycle 24,.insert 1 .negative,.cycle
   13,.cycle 25,.insert 2 .negative,.cycle 14,.cycle 26,.insert 3 .negative,.cycle 15,.cycle
   27,.insert 4 .negative,.cycle 16,.cycle 22,.cancel 0 0,.cycle 19,.cycle 22,.insert 0
   .negative,.cycle 21,.cycle 23,.insert 1 .negative,.cycle 22,.cycle 24,.insert 2 .negative,.cycle
   23,.cycle 25,.insert 3 .negative,.cycle 24,.cycle 26,.insert 4 .negative,.cycle 25,.cycle
   21,.cancel 0 0,.cycle 28,.cycle 21,.insert 0 .negative,.cycle 30,.cycle 22,.insert 1
   .negative,.cycle 31,.cycle 23,.insert 2 .negative,.cycle 32,.cycle 24,.insert 3 .negative,.cycle
   33,.cycle 25,.insert 4 .negative,.cycle 34,.cycle 20,.exposeCycle 1,.cycle 58,.cycle 39,.cycle
   21,.exposeCycle 1,.cycle 58,.cycle 38,.cycle 22,.braid 0 0 0,.cycle 37,.cycle 24,.exposeCycle
   1,.cycle 58,.cycle 35,.cycle 19,.exposeCycle 1,.cycle 58,.cycle 40,.cycle 20,.exposeCycle
   1,.cycle 58,.cycle 39,.cycle 21,.braid 0 0 0,.cycle 38,.cycle 23,.exposeCycle 1,.cycle 58,.cycle
   36,.cycle 18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle 19,.exposeCycle 1,.cycle 58,.cycle
   40,.cycle 20,.exposeCycle 1,.cycle 58,.cycle 39,.cycle 21,.braid 0 0 0,.cycle 38,.cycle
   17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle 18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle
   19,.braid 0 0 0,.cycle 40,.cycle 21,.exposeCycle 1,.cycle 58,.cycle 38,.cycle 16,.exposeCycle
   1,.cycle 58,.cycle 43,.cycle 17,.exposeCycle 1,.cycle 58,.cycle 42,.cycle 18,.exposeCycle
   1,.cycle 58,.cycle 41,.cycle 19,.braid 0 0 0,.cycle 40,.cycle 15,.exposeCycle 1,.cycle 58,.cycle
   44,.cycle 16,.braid 0 0 0,.cycle 43,.cycle 14,.braid 0 0 0,.cycle 45,.cycle 13,.exposeCycle
   1,.cycle 58,.cycle 46,.cycle 18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle 19,.exposeCycle
   1,.cycle 58,.cycle 40,.cycle 16,.exposeCycle 1,.cycle 58,.cycle 43,.cycle 17,.exposeCycle
   1,.cycle 58,.cycle 42,.cycle 18,.exposeCycle 1,.cycle 58,.cycle 41,.cycle 14,.braid 0 0 0,.cycle
   45,.cycle 16,.exposeCycle 1,.cycle 58,.cycle 43,.cycle 17,.exposeCycle 1,.cycle 58,.cycle
   42,.cycle 10,.braid 0 0 0,.cycle 49,.cycle 12,.cancel 0 0,.cycle 45,.cycle 12,.insert 2
   .negative,.cycle 47,.cycle 13,.insert 3 .negative,.cycle 48,.cycle 14,.insert 4 .negative,.cycle
   49,.cycle 6,.braid 0 0 0,.cycle 57,.cycle 5,.exposeCycle 1,.cycle 62,.cycle 58,.cycle
   8,.exposeCycle 1,.cycle 62,.cycle 55,.cycle 6,.braid 0 0 0,.cycle 57,.cycle 9,.cancel 0 0,.cycle
   52,.cycle 8,.cancel 0 0,.cycle 51,.cycle 8,.insert 3 .negative,.cycle 53,.cycle 9,.insert 4
   .negative,.cycle 54,.cycle 4,.cancel 0 0,.cycle 57,.cycle 3,.cancel 0 0,.cycle 56,.cycle
   2,.cancel 0 0,.cycle 55,.cycle 1,.cancel 0 0,.cycle 54,.cancel 0 0,.cycle 53,.insert 0
   .negative,.cycle 2,.cycle 54,.insert 1 .negative,.cycle 3,.cycle 55,.insert 2 .negative,.cycle
   4,.cycle 56,.insert 3 .negative,.cycle 5,.cycle 57,.insert 4 .negative,.cycle 6,.cycle 58,.cycle
   57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle 58,.braid 0 0 0,.cycle 5,.cycle 60,.exposeCycle
   1,.cycle 62,.cycle 3,.cycle 61,.exposeCycle 1,.cycle 62,.cycle 2,.cycle 56,.exposeCycle 1,.cycle
   62,.cycle 7,.cycle 55,.exposeCycle 1,.cycle 62,.cycle 8,.cycle 54,.exposeCycle 1,.cycle
   62,.cycle 9,.cycle 57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle 56,.exposeCycle 1,.cycle
   62,.cycle 7,.cycle 58,.exposeCycle 1,.cycle 62,.cycle 5,.cycle 59,.braid 0 0 0,.cycle 4,.cycle
   57,.braid 0 0 0,.cycle 6,.cycle 59,.exposeCycle 1,.cycle 62,.cycle 4,.cycle 55,.braid 0 0
   0,.cycle 8,.cycle 57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle 58,.exposeCycle 1,.cycle 62,.cycle
   5,.cycle 53,.exposeCycle 1,.cycle 62,.cycle 10,.cycle 54,.exposeCycle 1,.cycle 62,.cycle
   9,.cycle 55,.braid 0 0 0,.cycle 8,.cycle 57,.exposeCycle 1,.cycle 62,.cycle 6,.cycle
   52,.exposeCycle 1,.cycle 62,.cycle 11,.cycle 53,.exposeCycle 1,.cycle 62,.cycle 10,.cycle
   54,.exposeCycle 1,.cycle 62,.cycle 9,.cycle 55,.braid 0 0 0,.cycle 8,.cycle 46,.braid 0 0
   0,.cycle 17,.cycle 45,.exposeCycle 1,.cycle 62,.cycle 18,.cycle 44,.exposeCycle 1,.cycle
   62,.cycle 19,.cycle 43,.exposeCycle 1,.cycle 62,.cycle 20,.cycle 48,.exposeCycle 1,.cycle
   62,.cycle 15,.cycle 46,.braid 0 0 0,.cycle 17,.cycle 45,.exposeCycle 1,.cycle 62,.cycle
   18,.cycle 44,.exposeCycle 1,.cycle 62,.cycle 19,.cycle 49,.exposeCycle 1,.cycle 62,.cycle
   14,.cycle 48,.exposeCycle 1,.cycle 62,.cycle 15,.cycle 46,.braid 0 0 0,.cycle 17,.cycle
   45,.exposeCycle 1,.cycle 62,.cycle 18,.cycle 50,.exposeCycle 1,.cycle 62,.cycle 13,.cycle
   49,.exposeCycle 1,.cycle 62,.cycle 14,.cycle 48,.exposeCycle 1,.cycle 62,.cycle 15,.cycle
   46,.braid 0 0 0,.cycle 17,.cycle 51,.cancel 0 0,.cycle 10,.cycle 50,.cancel 0 0,.cycle 9,.cycle
   49,.cancel 0 0,.cycle 8,.cycle 48,.cancel 0 0,.cycle 7,.cycle 47,.cancel 0 0,.cycle 6,.cycle
   47,.insert 4 .negative,.cycle 8,.cycle 37,.braid 0 0 0,.cycle 18,.cycle 36,.exposeCycle 1,.cycle
   54,.cycle 19,.cycle 35,.exposeCycle 1,.cycle 54,.cycle 20,.cycle 34,.exposeCycle 1,.cycle
   54,.cycle 21,.cycle 39,.exposeCycle 1,.cycle 54,.cycle 16,.cycle 37,.braid 0 0 0,.cycle
   18,.cycle 36,.exposeCycle 1,.cycle 54,.cycle 19,.cycle 35,.exposeCycle 1,.cycle 54,.cycle
   20,.cycle 40,.exposeCycle 1,.cycle 54,.cycle 15,.cycle 39,.exposeCycle 1,.cycle 54,.cycle
   16,.cycle 37,.braid 0 0 0,.cycle 18,.cycle 36,.exposeCycle 1,.cycle 54,.cycle 19,.cycle
   41,.exposeCycle 1,.cycle 54,.cycle 14,.cycle 40,.exposeCycle 1,.cycle 54,.cycle 15,.cycle
   39,.exposeCycle 1,.cycle 54,.cycle 16,.cycle 37,.braid 0 0 0,.cycle 18,.cycle 42,.cancel 0
   0,.cycle 11,.cycle 41,.cancel 0 0,.cycle 10,.cycle 40,.cancel 0 0,.cycle 9,.cycle 39,.cancel 0
   0,.cycle 8,.cycle 38,.cancel 0 0,.cycle 7,.cycle 38,.insert 4 .negative,.cycle 9,.cycle
   28,.braid 0 0 0,.cycle 19,.cycle 27,.exposeCycle 1,.cycle 46,.cycle 20,.cycle 26,.exposeCycle
   1,.cycle 46,.cycle 21,.cycle 25,.exposeCycle 1,.cycle 46,.cycle 22,.cycle 30,.exposeCycle
   1,.cycle 46,.cycle 17,.cycle 28,.braid 0 0 0,.cycle 19,.cycle 27,.exposeCycle 1,.cycle 46,.cycle
   20,.cycle 26,.exposeCycle 1,.cycle 46,.cycle 21,.cycle 31,.exposeCycle 1,.cycle 46,.cycle
   16,.cycle 30,.exposeCycle 1,.cycle 46,.cycle 17,.cycle 28,.braid 0 0 0,.cycle 19,.cycle
   27,.exposeCycle 1,.cycle 46,.cycle 20,.cycle 32,.exposeCycle 1,.cycle 46,.cycle 15,.cycle
   31,.exposeCycle 1,.cycle 46,.cycle 16,.cycle 30,.exposeCycle 1,.cycle 46,.cycle 17,.cycle
   28,.braid 0 0 0,.cycle 19,.cycle 33,.cancel 0 0,.cycle 12,.cycle 32,.cancel 0 0,.cycle 11,.cycle
   31,.cancel 0 0,.cycle 10,.cycle 30,.cancel 0 0,.cycle 9,.cycle 29,.cancel 0 0,.cycle 8,.cycle
   29,.insert 4 .negative,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 25,.braid 0
   0 0,.cycle 14,.cycle 27,.exposeCycle 1,.cycle 38,.cycle 12,.cycle 28,.exposeCycle 1,.cycle
   38,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 38,.cycle 16,.cycle 24,.braid 0 0 0,.cycle
   15,.cycle 26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle 27,.exposeCycle 1,.cycle 38,.cycle
   12,.cycle 22,.exposeCycle 1,.cycle 38,.cycle 17,.cycle 23,.exposeCycle 1,.cycle 38,.cycle
   16,.cycle 24,.braid 0 0 0,.cycle 15,.cycle 26,.exposeCycle 1,.cycle 38,.cycle 13,.cycle
   21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 22,.braid 0 0 0,.cycle 17,.cycle 24,.exposeCycle
   1,.cycle 38,.cycle 15,.cycle 25,.exposeCycle 1,.cycle 38,.cycle 14,.cycle 20,.exposeCycle
   1,.cycle 38,.cycle 19,.cycle 21,.exposeCycle 1,.cycle 38,.cycle 18,.cycle 22,.braid 0 0 0,.cycle
   17,.cycle 24,.exposeCycle 1,.cycle 38,.cycle 15,.cycle 17,.braid 0 0 0,.cycle 22,.cycle
   19,.cancel 0 0,.cycle 18,.cycle 19,.insert 2 .negative,.cycle 20,.cycle 20,.insert 3
   .negative,.cycle 21,.cycle 21,.insert 4 .negative,.cycle 22,.cycle 16,.exposeCycle 1,.cycle
   42,.cycle 27,.cycle 15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 14,.exposeCycle 1,.cycle
   42,.cycle 29,.cycle 17,.exposeCycle 1,.cycle 42,.cycle 26,.cycle 16,.exposeCycle 1,.cycle
   42,.cycle 27,.cycle 18,.exposeCycle 1,.cycle 42,.cycle 25,.cycle 19,.braid 0 0 0,.cycle
   24,.cycle 17,.braid 0 0 0,.cycle 26,.cycle 15,.braid 0 0 0,.cycle 28,.cycle 13,.braid 0 0
   0,.cycle 30,.cycle 15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 17,.exposeCycle 1,.cycle
   42,.cycle 26,.cycle 19,.exposeCycle 1,.cycle 42,.cycle 24,.cycle 18,.exposeCycle 1,.cycle
   42,.cycle 25,.cycle 16,.exposeCycle 1,.cycle 42,.cycle 27,.cycle 17,.exposeCycle 1,.cycle
   42,.cycle 26,.cycle 12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle 13,.braid 0 0 0,.cycle
   30,.cycle 15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle 16,.exposeCycle 1,.cycle 42,.cycle
   27,.cycle 11,.exposeCycle 1,.cycle 42,.cycle 32,.cycle 12,.exposeCycle 1,.cycle 42,.cycle
   31,.cycle 13,.braid 0 0 0,.cycle 30,.cycle 15,.exposeCycle 1,.cycle 42,.cycle 28,.cycle
   10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 11,.exposeCycle 1,.cycle 42,.cycle 32,.cycle
   12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle 13,.braid 0 0 0,.cycle 30,.cycle 9,.exposeCycle
   1,.cycle 42,.cycle 34,.cycle 8,.exposeCycle 1,.cycle 42,.cycle 35,.cycle 7,.exposeCycle 1,.cycle
   42,.cycle 36,.cycle 10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 9,.exposeCycle 1,.cycle
   42,.cycle 34,.cycle 11,.exposeCycle 1,.cycle 42,.cycle 32,.cycle 12,.braid 0 0 0,.cycle
   31,.cycle 10,.braid 0 0 0,.cycle 33,.cycle 12,.exposeCycle 1,.cycle 42,.cycle 31,.cycle 8,.braid
   0 0 0,.cycle 35,.cycle 10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle 11,.exposeCycle 1,.cycle
   42,.cycle 32,.cycle 6,.exposeCycle 1,.cycle 42,.cycle 37,.cycle 7,.exposeCycle 1,.cycle
   42,.cycle 36,.cycle 8,.braid 0 0 0,.cycle 35,.cycle 10,.exposeCycle 1,.cycle 42,.cycle 33,.cycle
   5,.exposeCycle 1,.cycle 42,.cycle 38,.cycle 6,.exposeCycle 1,.cycle 42,.cycle 37,.cycle
   7,.exposeCycle 1,.cycle 42,.cycle 36,.cycle 8,.braid 0 0 0,.cycle 35,.cycle 4,.cancel 0 0,.cycle
   37,.cycle 3,.cancel 0 0,.cycle 36,.cycle 2,.cancel 0 0,.cycle 35,.cycle 1,.cancel 0 0,.cycle
   34,.cancel 0 0,.cycle 5,.cycle 4], .trim 32 true, .fixed 4 [.cycle 3,.cycle 28,.cancel 0
   0,.cycle 2,.cycle 27,.cancel 0 0,.cycle 1,.cycle 26,.cancel 0 0,.cycle 26,.insert 3
   .positive,.cycle 2,.cycle 27,.insert 2 .positive,.cycle 3,.cycle 28,.insert 1 .positive,.cycle
   4,.cycle 29,.insert 0 .positive,.cycle 5,.cycle 30,.cycle 29,.braid 0 0 0,.cycle 5,.cycle
   28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle
   26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle 31,.exposeCycle 1,.cycle 33,.cycle 3,.cycle
   29,.braid 0 0 0,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle 32,.exposeCycle
   1,.cycle 33,.cycle 2,.cycle 31,.exposeCycle 1,.cycle 33,.cycle 3,.cycle 29,.braid 0 0 0,.cycle
   5,.cycle 27,.braid 0 0 0,.cycle 7,.cycle 29,.exposeCycle 1,.cycle 33,.cycle 5,.cycle 25,.braid 0
   0 0,.cycle 9,.cycle 27,.exposeCycle 1,.cycle 33,.cycle 7,.cycle 28,.exposeCycle 1,.cycle
   33,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle 25,.exposeCycle 1,.cycle
   33,.cycle 9,.cycle 26,.braid 0 0 0,.cycle 8,.cycle 23,.braid 0 0 0,.cycle 11,.cycle
   22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle
   20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle
   23,.braid 0 0 0,.cycle 11,.cycle 22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 26,.exposeCycle
   1,.cycle 33,.cycle 8,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle 23,.braid 0 0 0,.cycle
   11,.cycle 21,.braid 0 0 0,.cycle 13,.cycle 23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle
   19,.braid 0 0 0,.cycle 15,.cycle 21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle 22,.exposeCycle
   1,.cycle 33,.cycle 12,.cycle 23,.insert 3 .positive,.cycle 13,.cycle 24,.insert 2
   .positive,.cycle 14,.cycle 25,.insert 1 .positive,.cycle 15,.cycle 22,.exposeCycle 1,.cycle
   39,.cycle 18,.cycle 23,.exposeCycle 1,.cycle 39,.cycle 17,.cycle 21,.exposeCycle 1,.cycle
   39,.cycle 19,.cycle 19,.braid 0 0 0,.cycle 21,.cycle 21,.braid 0 0 0,.cycle 19,.cycle 23,.braid
   0 0 0,.cycle 17,.cycle 22,.exposeCycle 1,.cycle 39,.cycle 18,.cycle 20,.exposeCycle 1,.cycle
   39,.cycle 20,.cycle 21,.exposeCycle 1,.cycle 39,.cycle 19,.cycle 22,.insert 3 .positive,.cycle
   20,.cycle 23,.insert 2 .positive,.cycle 21,.cycle 24,.insert 1 .positive,.cycle 22,.cycle
   21,.exposeCycle 1,.cycle 45,.cycle 25,.cycle 22,.exposeCycle 1,.cycle 45,.cycle 24,.cycle
   20,.exposeCycle 1,.cycle 45,.cycle 26,.cycle 18,.braid 0 0 0,.cycle 28,.cycle 20,.braid 0 0
   0,.cycle 26,.cycle 22,.braid 0 0 0,.cycle 24,.cycle 21,.exposeCycle 1,.cycle 45,.cycle 25,.cycle
   19,.exposeCycle 1,.cycle 45,.cycle 27,.cycle 20,.exposeCycle 1,.cycle 45,.cycle 26,.cycle
   21,.insert 3 .positive,.cycle 27,.cycle 22,.insert 2 .positive,.cycle 28,.cycle 23,.insert 1
   .positive,.cycle 29,.cycle 20,.exposeCycle 1,.cycle 51,.cycle 32,.cycle 21,.exposeCycle 1,.cycle
   51,.cycle 31,.cycle 19,.exposeCycle 1,.cycle 51,.cycle 33,.cycle 17,.braid 0 0 0,.cycle
   35,.cycle 19,.braid 0 0 0,.cycle 33,.cycle 21,.braid 0 0 0,.cycle 31,.cycle 20,.exposeCycle
   1,.cycle 51,.cycle 32,.cycle 18,.exposeCycle 1,.cycle 51,.cycle 34,.cycle 19,.exposeCycle
   1,.cycle 51,.cycle 33,.cycle 15,.exposeCycle 1,.cycle 51,.cycle 37,.cycle 16,.exposeCycle
   1,.cycle 51,.cycle 36,.cycle 17,.braid 0 0 0,.cycle 35,.cycle 14,.exposeCycle 1,.cycle 51,.cycle
   38,.cycle 15,.exposeCycle 1,.cycle 51,.cycle 37,.cycle 16,.braid 0 0 0,.cycle 36,.cycle
   13,.exposeCycle 1,.cycle 51,.cycle 39,.cycle 14,.braid 0 0 0,.cycle 38,.cycle 16,.exposeCycle
   1,.cycle 51,.cycle 36,.cycle 12,.exposeCycle 1,.cycle 51,.cycle 40,.cycle 13,.exposeCycle
   1,.cycle 51,.cycle 39,.cycle 14,.braid 0 0 0,.cycle 38,.cycle 11,.exposeCycle 1,.cycle 51,.cycle
   41,.cycle 12,.braid 0 0 0,.cycle 40,.cycle 14,.exposeCycle 1,.cycle 51,.cycle 38,.cycle
   10,.cancel 0 0,.cycle 40,.cycle 9,.cancel 0 0,.cycle 39,.cycle 8,.cancel 0 0,.cycle 38,.cycle
   7,.cancel 0 0,.cycle 37,.cycle 7,.insert 0 .positive,.cycle 39,.cycle 3,.cancel 0 0,.cycle
   41,.cycle 2,.cancel 0 0,.cycle 40,.cycle 1,.cancel 0 0,.cycle 39,.cancel 0 0,.cycle 38,.insert 3
   .positive,.cycle 2,.cycle 39,.insert 2 .positive,.cycle 3,.cycle 40,.insert 1 .positive,.cycle
   4,.cycle 41,.insert 0 .positive,.cycle 5,.cycle 42,.cycle 41,.cancel 0 0,.cycle 3,.cycle
   40,.cancel 0 0,.cycle 2,.cycle 39,.cancel 0 0,.cycle 1,.cycle 40,.insert 1 .positive,.cycle
   2,.cycle 41,.insert 0 .positive,.cycle 3,.cycle 39,.braid 0 0 0,.cycle 5,.cycle 36,.exposeCycle
   1,.cycle 43,.cycle 8,.cycle 37,.braid 0 0 0,.cycle 7,.cycle 39,.exposeCycle 1,.cycle 43,.cycle
   5,.cycle 35,.cancel 0 0,.cycle 7,.cycle 34,.cancel 0 0,.cycle 6,.cycle 33,.cancel 0 0,.cycle
   5,.cycle 34,.insert 1 .positive,.cycle 6,.cycle 35,.insert 0 .positive,.cycle 7,.cycle 33,.braid
   0 0 0,.cycle 9,.cycle 30,.cancel 0 0,.cycle 10,.cycle 29,.cancel 0 0,.cycle 9,.cycle 28,.cancel
   0 0,.cycle 8,.cycle 23,.cancel 0 0,.cycle 11,.cycle 22,.cancel 0 0,.cycle 10,.cycle 21,.cancel 0
   0,.cycle 9,.cycle 16,.cancel 0 0,.cycle 12,.cycle 15,.cancel 0 0,.cycle 11,.cycle 14,.cancel 0
   0,.cycle 10,.cycle 9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 10,.braid 0 0 0,.cycle 14,.cycle
   12,.exposeCycle 1,.cycle 23,.cycle 12,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle
   9,.braid 0 0 0,.cycle 15,.cycle 11,.exposeCycle 1,.cycle 23,.cycle 13,.cycle 7,.braid 0 0
   0,.cycle 17,.cycle 9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 10,.exposeCycle 1,.cycle
   23,.cycle 14,.cycle 6,.exposeCycle 1,.cycle 23,.cycle 18,.cycle 7,.braid 0 0 0,.cycle 17,.cycle
   9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 5,.braid 0 0 0,.cycle 19,.cycle 7,.exposeCycle
   1,.cycle 23,.cycle 17,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 4,.exposeCycle 1,.cycle
   23,.cycle 20,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle 6,.braid 0 0 0,.cycle 18,.cycle
   3,.cancel 0 0,.cycle 19,.cycle 2,.cancel 0 0,.cycle 18,.cycle 1,.cancel 0 0,.cycle 17,.cancel 0
   0], .fixed 4 [.cycle 8,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12], .fixed 4 [.cycle
   1,.exposeCycle 1,.cycle 13], .fixed 4 [.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 10]]

private def replay43 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12,
   .cancel 0 0]]

private def replay44 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 8, .braid 0 0 0], .flype 2 2 11 false, .fixed 5 [.cycle 11, .braid 0 0 0,
   .cycle 2, .cancel 0 0]]

def replayTables32242_0 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 4, 3, 4, 3, 3, 2, 1, 3, 2], [([p 0,p 0,p 1,p 0,p 4,m 3,p 4,m 3,m 3,p 2,p 1,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,m 4,p 3,m 4,m 3,m 3,p 2,p 1,m 3,m 2], replay0),
     ([p 0,p 0,p 1,m 0,m 4,p 3,m 4,m 3,m 3,p 2,m 1,m 3,m 2], replay1)]),
   ([0, 0, 1, 0, 3, 4, 3, 4, 3, 2, 1, 3, 2], [([p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 4,p 3,m 2,m 1,p 3,p 2], replay0),
     ([p 0,p 0,m 1,p 0,m 3,m 4,p 3,m 4,p 3,m 2,m 1,p 3,p 2], replay2),
     ([p 0,p 0,p 1,m 0,p 3,m 4,p 3,m 4,m 3,p 2,p 1,m 3,p 2], replay3),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 4,m 3,p 2,p 1,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,p 3,m 4,p 3,m 4,m 3,p 2,m 1,m 3,p 2], replay3),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 4,m 3,p 2,m 1,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,m 3,p 4,m 3,p 4,p 3,m 2,p 1,p 3,m 2], replay3),
     ([p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 4,p 3,m 2,p 1,p 3,m 2], replay0),
     ([p 0,p 0,p 1,m 0,m 3,p 4,m 3,p 4,p 3,m 2,m 1,p 3,m 2], replay4),
     ([p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 4,p 3,m 2,m 1,p 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,p 4,m 3,p 4,m 3,p 2,p 1,m 3,m 2], replay0),
     ([p 0,p 0,p 1,p 0,m 3,p 4,m 3,p 4,m 3,p 2,p 1,m 3,m 2], replay0),
     ([p 0,p 0,m 1,p 0,p 3,m 4,p 3,m 4,m 3,p 2,p 1,m 3,m 2], replay3),
     ([p 0,p 0,m 1,m 0,m 3,m 4,p 3,m 4,m 3,p 2,p 1,m 3,m 2], replay0),
     ([p 0,p 0,p 1,m 0,p 3,p 4,m 3,p 4,m 3,p 2,m 1,m 3,m 2], replay5),
     ([p 0,p 0,p 1,p 0,p 3,m 4,p 3,m 4,m 3,p 2,m 1,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 4,m 3,p 2,m 1,m 3,m 2], replay0),
     ([p 0,p 0,p 1,m 0,m 3,m 4,p 3,m 4,m 3,p 2,m 1,m 3,m 2], replay4)]),
   ([0, 0, 1, 0, 4, 3, 3, 3, 2, 1, 4, 3, 2], [([p 0,p 0,m 1,m 0,p 4,m 3,m 3,m 3,m 2,p 1,p 4,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 3,m 3,m 2,m 1,p 4,m 3,p 2], replay6),
     ([p 0,p 0,m 1,m 0,p 4,m 3,m 3,m 3,p 2,p 1,p 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 3,m 3,m 2,p 1,p 4,m 3,m 2], replay6),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 3,m 3,p 2,m 1,p 4,m 3,m 2], replay7),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 3,m 3,m 2,m 1,p 4,m 3,m 2], replay0)]),
   ([0, 0, 1, 0, 3, 3, 4, 3, 2, 1, 4, 3, 2], [([p 0,p 0,m 1,m 0,m 3,m 3,p 4,m 3,p 2,p 1,p 4,p 3,p 2], replay0),
     ([p 0,p 0,m 1,p 0,m 3,m 3,p 4,m 3,m 2,p 1,p 4,p 3,p 2], replay8),
     ([p 0,p 0,p 1,m 0,m 3,m 3,p 4,m 3,p 2,m 1,p 4,p 3,p 2], replay9),
     ([p 0,p 0,p 1,p 0,m 3,m 3,p 4,m 3,m 2,m 1,p 4,p 3,p 2], replay0),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 4,p 3,p 2,p 1,m 4,p 3,p 2], replay10),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 4,p 3,p 2,m 1,m 4,p 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 4,p 3,p 2,m 1,m 4,p 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 4,p 3,m 2,m 1,m 4,p 3,p 2], replay0),
     ([p 0,p 0,p 1,p 0,m 3,m 3,p 4,m 3,m 2,p 1,p 4,m 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,p 3,p 4,m 3,p 2,m 1,p 4,m 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,p 3,p 4,m 3,m 2,m 1,p 4,m 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 4,p 3,m 2,p 1,m 4,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 4,p 3,m 2,m 1,m 4,m 3,p 2], replay11),
     ([p 0,p 0,m 1,p 0,m 3,m 3,p 4,m 3,p 2,p 1,p 4,p 3,m 2], replay6),
     ([p 0,p 0,p 1,p 0,m 3,m 3,p 4,m 3,p 2,m 1,p 4,p 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 4,p 3,p 2,m 1,m 4,p 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 4,p 3,m 2,m 1,m 4,p 3,m 2], replay0),
     ([p 0,p 0,p 1,p 0,m 3,m 3,p 4,m 3,p 2,p 1,p 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,p 3,p 4,m 3,p 2,m 1,p 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,p 3,p 4,m 3,m 2,m 1,p 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 4,p 3,p 2,p 1,m 4,m 3,m 2], replay0),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 4,p 3,m 2,p 1,m 4,m 3,m 2], replay11),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 4,p 3,p 2,m 1,m 4,m 3,m 2], replay9),
     ([p 0,p 0,m 1,p 0,p 3,p 3,m 4,p 3,m 2,m 1,m 4,m 3,m 2], replay12),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 4,p 3,m 2,m 1,m 4,m 3,m 2], replay0)]),
   ([0, 0, 1, 0, 3, 4, 3, 3, 2, 1, 3, 2, 4], [([p 0,p 0,p 1,p 0,m 3,p 4,m 3,m 3,p 2,p 1,m 3,m 2,p 4], replay13)]),
   ([0, 0, 1, 0, 3, 3, 3, 2, 1, 4, 3, 2, 4], [([p 0,p 0,m 1,m 0,m 3,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4], replay13),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 3,m 2,m 1,p 4,m 3,p 2,p 4], replay14),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4], replay13),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 3,m 2,p 1,p 4,m 3,m 2,p 4], replay14),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 3,p 2,m 1,p 4,m 3,m 2,p 4], replay15),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 3,m 2,m 1,p 4,m 3,m 2,p 4], replay13)])]

def replayCodes32242_0 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 4, 3, 4, 3, 3, 2, 1, 3, 2], [21204553771820, 21204555398423, 21230492822903]),
   ([0, 0, 1, 0, 3, 4, 3, 4, 3, 2, 1, 3, 2], [17808912601371, 17808930476701, 18066161120470, 18066161120591, 18092098545071, 18092098545192, 20921403553370, 20921403553491, 20947340977971, 20947340978092, 21204571620651, 21204571633840, 21204589495981, 21204589511953, 21230509045131, 21230526920461, 21230526921913, 21230526936433]),
   ([0, 0, 1, 0, 4, 3, 3, 3, 2, 1, 4, 3, 2], [18216603559452, 18218961507022, 21354817577292, 21355031934842, 21357175524862, 21357389882412]),
   ([0, 0, 1, 0, 3, 3, 4, 3, 2, 1, 4, 3, 2], [17931079286880, 17931293644430, 17933437234450, 17933651592000, 17956998994540, 17959356942110, 17959356943562, 17959571302443, 18216605314920, 18218748729490, 18218963088371, 18242525025363, 18244882972933, 21069507662270, 21071865609840, 21097785320283, 21097999679164, 21354819332760, 21357177106211, 21357391465092, 21380739043203, 21380953400753, 21383096990773, 21383311172752, 21383311348323]),
   ([0, 0, 1, 0, 3, 4, 3, 3, 2, 1, 3, 2, 4], [30173542086590]),
   ([0, 0, 1, 0, 3, 3, 3, 2, 1, 4, 3, 2, 4], [29901910250422, 29902124609182, 30187202433862, 30187221919702, 30187416792622, 30187436278462])]

def replayTables32242_1 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 4, 3, 4, 3, 2, 1, 3, 3, 2], [([p 0,p 0,p 1,m 0,m 4,p 3,m 4,m 3,p 2,p 1,m 3,m 3,m 2], replay16)]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 4, 3, 3, 2], [([p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 2,m 1,p 4,p 3,p 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,p 4,m 3,m 2,m 1,p 4,p 3,p 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,p 2,m 1,m 4,m 3,m 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 2,m 1,m 4,m 3,m 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 2,m 1,p 4,p 3,p 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,p 4,m 3,m 2,m 1,p 4,p 3,p 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,p 2,m 1,m 4,m 3,m 3,m 2], replay0),
     ([p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 2,m 1,m 4,m 3,m 3,m 2], replay0)]),
   ([0, 0, 1, 0, 4, 3, 3, 2, 1, 3, 4, 3, 2], [([p 0,p 0,p 1,m 0,m 4,m 3,m 3,p 2,p 1,m 3,m 4,p 3,m 2], replay15)]),
   ([0, 0, 1, 0, 3, 3, 2, 1, 4, 3, 4, 3, 2], [([p 0,p 0,p 1,m 0,m 3,m 3,m 2,p 1,m 4,p 3,m 4,m 3,p 2], replay17)]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 3, 3, 2, 4], []),
   ([0, 0, 1, 0, 3, 3, 2, 1, 3, 4, 3, 2, 4], [([p 0,p 0,p 1,m 0,m 3,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4], replay18)])]

def replayCodes32242_1 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 4, 3, 4, 3, 2, 1, 3, 3, 2], [21328883549282]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 4, 3, 3, 2], [17893077692920, 17893097180091, 18206683110672, 18206702597843, 21031506069641, 21031525556812, 21345111487393, 21345130974564]),
   ([0, 0, 1, 0, 4, 3, 3, 2, 1, 3, 4, 3, 2], [21106745904982]),
   ([0, 0, 1, 0, 3, 3, 2, 1, 4, 3, 4, 3, 2], [18252729216602]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 3, 3, 2, 4], []),
   ([0, 0, 1, 0, 3, 3, 2, 1, 3, 4, 3, 2, 4], [33303078838932])]

def replayTables32242_2 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 3, 3, 2], [([p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,p 4,m 3,m 2,m 1,p 4,m 3,m 3,m 3,p 2], replay19),
     ([p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,p 4,m 3,m 3,m 3,m 2], replay0),
     ([p 0,p 0,m 1,p 0,p 4,m 3,m 2,p 1,p 4,m 3,m 3,m 3,m 2], replay19),
     ([p 0,p 0,p 1,m 0,p 4,m 3,p 2,m 1,p 4,m 3,m 3,m 3,m 2], replay18),
     ([p 0,p 0,p 1,p 0,p 4,m 3,m 2,m 1,p 4,m 3,m 3,m 3,m 2], replay0)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 4, 3, 3, 2], [([p 0,p 0,p 1,p 0,m 3,m 2,p 1,p 4,m 3,p 4,m 3,m 3,p 2], replay0),
     ([p 0,p 0,m 1,m 0,m 3,m 2,p 1,m 4,p 3,m 4,m 3,m 3,p 2], replay0),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,m 4,p 3,m 4,m 3,m 3,p 2], replay20)]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 3, 3, 4, 3, 2], [([p 0,p 0,m 1,m 0,m 4,m 3,p 2,p 1,m 3,m 3,m 4,p 3,m 2], replay0),
     ([p 0,p 0,p 1,m 0,m 4,m 3,p 2,m 1,m 3,m 3,m 4,p 3,m 2], replay18),
     ([p 0,p 0,p 1,p 0,p 4,m 3,p 2,p 1,m 3,m 3,p 4,m 3,m 2], replay0)]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 4, 3, 2], []),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 3, 3, 2, 4], [([p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,m 3,m 3,p 2,p 4], replay13),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,m 3,m 3,p 2,p 4], replay20),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,m 3,m 3,m 3,m 2,p 4], replay13),
     ([p 0,p 0,m 1,p 0,m 3,m 2,p 1,p 4,m 3,m 3,m 3,m 2,p 4], replay20),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,p 4,m 3,m 3,m 3,m 2,p 4], replay21),
     ([p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,m 3,m 3,m 3,m 2,p 4], replay13)]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 3, 4, 3, 2, 4], [([p 0,p 0,p 1,p 0,m 3,p 2,p 1,m 3,m 3,p 4,m 3,m 2,p 4], replay13),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,m 3,m 4,p 3,m 2,m 4], replay13),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,m 3,m 4,p 3,m 2,m 4], replay21)])]

def replayCodes32242_2 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 4, 3, 2, 1, 4, 3, 3, 3, 2], [18202997970972, 18203017458022, 21341424576132, 21341426346362, 21341444063182, 21341445833412]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 4, 3, 3, 2], [18205252829930, 18207415907363, 18207417678803]),
   ([0, 0, 1, 0, 4, 3, 2, 1, 3, 3, 4, 3, 2], [21107773410483, 21107792897533, 21367147640400]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 4, 3, 2], []),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 3, 3, 2, 4], [29900673378742, 29900675150182, 30185984888302, 30185985048022, 30185986659742, 30185986819462]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 3, 4, 3, 2, 4], [30188323347370, 33303172248633, 33303174020073])]

def replayTables32242_3 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 3, 2, 1, 4, 3, 2, 4, 3], [([p 0,p 0,m 1,m 0,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 2,m 1,p 4,m 3,p 2,p 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 2,p 1,p 4,m 3,m 2,p 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 3,p 2,m 1,p 4,m 3,m 2,p 4,p 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 2,m 1,p 4,m 3,m 2,p 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 3,p 2,p 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,p 2,p 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 2,p 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 3,p 2,m 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,p 2,m 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 2,m 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 2,m 1,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 3,p 2,p 1,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,m 3,p 2,m 1,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,p 2,m 1,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 2,m 1,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 3,m 2,p 1,p 4,m 3,p 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,m 0,p 3,p 3,p 2,m 1,p 4,m 3,p 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,p 3,m 2,m 1,p 4,m 3,p 2,p 4,m 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 3,m 2,m 1,p 4,m 3,p 2,p 4,m 3], replay19),
     ([p 0,p 0,m 1,m 0,m 3,m 3,p 2,p 1,p 4,m 3,m 2,p 4,m 3], replay23),
     ([p 0,p 0,p 1,m 0,p 3,p 3,m 2,p 1,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,p 3,m 2,p 1,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 3,m 2,p 1,p 4,m 3,m 2,p 4,m 3], replay19),
     ([p 0,p 0,m 1,m 0,p 3,p 3,p 2,m 1,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 3,p 2,m 1,p 4,m 3,m 2,p 4,m 3], replay18),
     ([p 0,p 0,p 1,m 0,p 3,p 3,m 2,m 1,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,p 3,m 2,m 1,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,m 3,m 2,m 1,p 4,m 3,m 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,p 0,p 3,p 3,m 2,m 1,m 4,p 3,p 2,m 4,m 3], replay22),
     ([p 0,p 0,m 1,p 0,p 3,p 3,p 2,m 1,m 4,p 3,m 2,m 4,m 3], replay22)]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 3, 2, 3, 4], []),
   ([0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 4, 3, 4], [([p 0,p 0,p 1,p 0,m 3,m 3,p 2,p 1,m 3,m 2,p 4,m 3,p 4], replay24)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 4, 3, 2, 3], [([p 0,p 0,p 1,m 0,m 3,p 2,p 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 2,p 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3], replay25),
     ([p 0,p 0,m 1,m 0,p 3,p 2,m 1,m 4,p 3,m 4,m 3,p 2,m 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,m 2,m 1,m 4,p 3,m 4,m 3,p 2,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,m 4,p 3,m 4,m 3,p 2,m 3], replay22)]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 2, 4, 3], [([p 0,p 0,m 1,m 0,m 3,p 2,m 1,m 3,m 4,p 3,p 2,m 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,m 2,p 1,p 3,p 4,m 3,p 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,p 1,p 3,p 4,m 3,p 2,p 4,m 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,m 2,m 1,p 3,p 4,m 3,p 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 3,p 4,m 3,p 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,p 0,p 3,m 2,p 1,p 3,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,p 1,p 0,p 3,m 2,m 1,p 3,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 3,p 4,m 3,m 2,p 4,m 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 3], replay21)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 3, 2, 3, 4], [])]

def replayCodes32242_3 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 3, 2, 1, 4, 3, 2, 4, 3], [24687354106581, 24687373593631, 24713289759621, 24713291529851, 24713309246671, 24713311016901, 24970520416700, 24970520416821, 24970522187051, 24970539903871, 24970539903992, 24970541674101, 24970541675553, 24996457840091, 24996477327141, 24996477328593, 24996479100154, 27825782483302, 27825800023220, 27825801794781, 27825801970352, 27851718136342, 27851719732090, 27851719732211, 27851719906572, 27851737447821, 27851737623392, 27851739219261, 27851739219382, 27851739393622, 28108969875251, 28134905528291]),
   ([0, 0, 1, 0, 3, 4, 3, 2, 1, 3, 2, 3, 4], []),
   ([0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 4, 3, 4], [30777716860540]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 4, 3, 2, 3], [23885548657829, 23885548657950, 23885548817670, 23885550429390, 23885550429511, 23885550589110, 23885550590562, 26766766010931, 26766766011052, 26766766025572, 26766767621562, 26766767782492, 26766767782613]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 4, 3, 2, 4, 3], [24970615597962, 24996551250881, 24996551251002, 24996553022442, 24996553022563, 27825854780439, 27825854780560, 27825856552000, 27825856552121, 27851792203830, 27851793975270, 27851793976722, 28134979627602]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 3, 2, 3, 4], [])]

def replayTables32242_4 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 4, 3, 4], []),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 3, 2, 3], [([p 0,p 0,p 1,p 0,m 2,p 1,p 4,m 3,p 4,m 3,m 3,p 2,m 3], replay13),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,p 3,m 4,m 3,m 3,p 2,m 3], replay13),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,m 4,m 3,m 3,p 2,m 3], replay26)]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 4, 3, 2, 3], [([p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 4,m 3,p 4,p 3,m 2,p 3], replay27),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 4,m 3,p 4,p 3,m 2,p 3], replay13),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 4,m 3,p 4,p 3,m 2,p 3], replay13),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 4,m 3,p 4,p 3,m 2,p 3], replay27),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 4,m 3,p 4,p 3,m 2,p 3], replay13),
     ([p 0,p 0,m 1,p 0,p 2,m 1,m 3,m 4,p 3,m 4,p 3,m 2,p 3], replay28),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 4,m 3,p 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 4,m 3,p 4,m 3,p 2,m 3], replay28),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,p 4,m 3,p 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,p 1,m 0,p 2,p 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay27),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay27),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay27),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 4,p 3,m 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,p 3,m 4,m 3,p 2,m 3], replay13),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,p 3,m 4,m 3,p 2,m 3], replay26)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 3, 3, 2, 4, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,m 3,m 3,p 2,p 4,m 3], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,m 3,m 3,p 2,p 4,m 3], replay26),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 3,m 3,m 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 3,m 3,m 2,p 4,m 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 3,m 3,m 2,p 4,m 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 3,m 3,m 2,p 4,m 3], replay23)]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 4, 3, 2, 4, 3], [([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 3,p 4,m 3,p 2,p 4,p 3], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 3,p 4,m 3,p 2,p 4,p 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 3,p 4,m 3,p 2,p 4,p 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 3,p 4,m 3,p 2,p 4,p 3], replay23),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 3,m 3,p 4,m 3,m 2,p 4,p 3], replay26),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 3,m 3,p 4,m 3,m 2,p 4,p 3], replay23),
     ([p 0,p 0,m 1,p 0,p 2,p 1,m 3,m 3,m 4,p 3,p 2,m 4,p 3], replay26),
     ([p 0,p 0,p 1,p 0,p 2,m 1,m 3,m 3,m 4,p 3,p 2,m 4,p 3], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 3,m 4,p 3,p 2,m 4,p 3], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 3,m 4,p 3,p 2,m 4,p 3], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 3,m 4,p 3,m 2,m 4,p 3], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 3,m 4,p 3,m 2,m 4,p 3], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 3,p 4,m 3,p 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 3,p 4,m 3,p 2,p 4,m 3], replay23),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 3,p 4,m 3,p 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 3,p 4,m 3,m 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 3,p 4,m 3,m 2,p 4,m 3], replay23),
     ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,m 3,p 4,m 3,m 2,p 4,m 3], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 3,m 4,p 3,p 2,m 4,m 3], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 3,m 4,p 3,p 2,m 4,m 3], replay26),
     ([p 0,p 0,m 1,p 0,m 2,m 1,p 3,p 3,m 4,p 3,m 2,m 4,m 3], replay30),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 3,m 4,p 3,m 2,m 4,m 3], replay23),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 3,m 4,p 3,m 2,m 4,m 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 3,m 4,p 3,m 2,m 4,m 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 3,m 4,p 3,m 2,m 4,m 3], replay23)]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 3, 2, 3, 4], [([p 0,p 0,p 1,p 0,m 2,p 1,m 3,p 4,m 3,m 3,p 2,m 3,p 4], replay23),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 4,m 3,m 3,p 2,m 3,m 4], replay23),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 4,m 3,m 3,p 2,m 3,m 4], replay26)])]

def replayCodes32242_4 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 3, 2, 1, 3, 3, 2, 4, 3, 4], []),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 3, 2, 3], [26762449989210, 26762646633933, 26762646794863]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 4, 3, 2, 3], [23885557164250, 23885557164371, 23885557310781, 23885557325301, 23885557325422, 23887720385431, 26764609523521, 26764609684451, 26764611293630, 26766772584740, 26766772584861, 26766772598171, 26766772745791, 26766772745912, 26766772759101, 26766772760553, 26766774371063, 26766774531993]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 3, 3, 2, 4, 3], [27825670040422, 27825670201352, 27851607450382, 27851607463692, 27851607611312, 27851607624622]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 4, 3, 2, 4, 3], [24687454236380, 24687454249690, 24687454397310, 24687454410620, 24713391659650, 24713391820580, 24970622316850, 24970622477780, 24970622479232, 24970622493873, 24996559903833, 24996559918474, 27825861515420, 27825861530061, 27825882626290, 27851798940021, 27851798954662, 27851820036250, 28109050709543, 28109050870473, 28134967035132, 28134988119503, 28134988132813, 28134988280433, 28134988293743]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 3, 2, 3, 4], [30678804460690, 33817250554473, 33817250715403])]

def replayTables32242_5 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 4, 3, 4], [([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 3,m 3,p 2,p 4,m 3,p 4], replay24),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 3,m 3,p 2,p 4,m 3,p 4], replay26),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 3,m 3,m 2,p 4,m 3,p 4], replay24),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 3,m 3,m 2,p 4,m 3,p 4], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 3,m 3,m 2,p 4,m 3,p 4], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 3,m 3,m 2,p 4,m 3,p 4], replay24)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 4, 3, 3], [([p 0,p 0,m 1,m 0,m 3,p 2,m 1,p 4,m 3,p 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 2,m 1,p 4,m 3,p 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 2,p 1,p 4,m 3,m 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,m 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,m 1,p 4,m 3,m 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,m 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 2,m 1,p 4,m 3,m 2,p 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 2,m 1,m 4,p 3,p 2,m 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,p 2,m 1,m 4,p 3,m 2,m 4,p 3,p 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3], replay24),
     ([p 0,p 0,p 1,m 0,p 3,m 2,m 1,p 4,m 3,p 2,p 4,m 3,m 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,p 2,p 4,m 3,m 3], replay20),
     ([p 0,p 0,m 1,m 0,p 3,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3], replay24),
     ([p 0,p 0,m 1,p 0,p 3,m 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,m 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3], replay20),
     ([p 0,p 0,p 1,m 0,p 3,p 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3], replay21),
     ([p 0,p 0,p 1,p 0,p 3,m 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3], replay24),
     ([p 0,p 0,p 1,m 0,p 3,p 2,p 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,p 2,p 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,p 0,p 3,m 2,p 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,p 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,p 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,p 1,p 0,p 3,m 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,m 4,p 3,p 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,p 0,p 3,p 2,p 1,m 4,p 3,m 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,p 1,p 0,p 3,p 2,m 1,m 4,p 3,m 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,p 2,m 1,m 4,p 3,m 2,m 4,m 3,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,m 4,p 3,m 2,m 4,m 3,m 3], replay22)]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 2, 4, 3, 4, 3], [([p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,m 2,p 4,m 3,p 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,m 2,p 4,m 3,p 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,p 1,m 3,p 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,p 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,p 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,m 1,m 3,p 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,m 1,p 0,m 3,p 2,p 1,m 3,m 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,p 2,m 1,m 3,m 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,m 1,m 3,m 2,m 4,p 3,m 4,p 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 3,p 2,p 4,m 3,p 4,m 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,m 2,p 1,p 3,m 2,p 4,m 3,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,p 1,p 3,m 2,p 4,m 3,p 4,m 3], replay22),
     ([p 0,p 0,p 1,m 0,p 3,m 2,m 1,p 3,m 2,p 4,m 3,p 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 3,m 2,p 4,m 3,p 4,m 3], replay22),
     ([p 0,p 0,p 1,p 0,m 3,p 2,p 1,m 3,m 2,p 4,m 3,p 4,m 3], replay31),
     ([p 0,p 0,m 1,p 0,p 3,m 2,m 1,p 3,p 2,m 4,p 3,m 4,m 3], replay22),
     ([p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,m 2,m 4,p 3,m 4,m 3], replay31),
     ([p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,m 2,m 4,p 3,m 4,m 3], replay21)]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 3, 3, 4], [([p 0,p 0,p 1,p 0,m 3,m 2,p 1,p 4,m 3,p 2,m 3,m 3,p 4], replay24)]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 4, 3, 4], []),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 3, 3], [([p 0,p 0,p 1,m 0,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3,m 3], replay32)])]

def replayCodes32242_5 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 4, 3, 4], [30775460830302, 30775460991232, 30777818763352, 30777818776662, 30777818924282, 30777818937592]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 4, 3, 3], [24213305158560, 24213305319611, 24215661495620, 24215661495741, 24215663106251, 24215663267181, 24215663267302, 24239047871171, 24241405657811, 27637043580741, 27637043595382, 27637045352181, 27637045366822, 27639401367381, 27639401382022, 27639401527101, 27639401541742, 27639403138821, 27639403153462, 27639403298541, 27639403313182, 27662785972460, 27662785972581, 27662786132301, 27662787744021, 27662787744142, 27662787903741, 27662787905193, 27665143918941, 27665145690381, 27665145691833, 27665145852884]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 2, 4, 3, 4, 3], [24766972889451, 24766974660891, 25028490724150, 25028490724271, 25028492495711, 25028492495832, 25028705081821, 25028706853261, 25028706854713, 27905169338091, 27905381925290, 27905381925411, 27905383696851, 27905383696972, 27905401264720, 28166901530461, 28167133459873, 28167135231313]),
   ([0, 0, 1, 0, 3, 2, 1, 4, 3, 2, 3, 3, 4], [30749534546050]),
   ([0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 4, 3, 4], []),
   ([0, 0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 3, 3], [27540769371842])]

def replayTables32242_6 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 3, 3], [([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 4,m 3,p 2,p 4,p 3,p 3], replay24),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 4,m 3,p 2,p 4,p 3,p 3], replay24),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 4,m 3,m 2,p 4,p 3,p 3], replay24),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 4,m 3,m 2,p 4,p 3,p 3], replay24),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,p 3,p 3], replay24),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,p 3,p 2,m 4,p 3,p 3], replay26),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,p 3,p 3], replay24),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 4,p 3,m 2,m 4,p 3,p 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3,p 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3,p 3], replay24),
     ([p 0,p 0,m 1,p 0,m 2,m 1,p 3,p 4,m 3,p 2,p 4,m 3,m 3], replay33),
     ([p 0,p 0,m 1,p 0,p 2,m 1,p 3,p 4,m 3,m 2,p 4,m 3,m 3], replay34),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 4,p 3,p 2,m 4,m 3,m 3], replay24),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 4,p 3,p 2,m 4,m 3,m 3], replay24),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,m 3,m 3], replay35),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 4,p 3,m 2,m 4,m 3,m 3], replay24),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 4,p 3,m 2,m 4,m 3,m 3], replay24),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 3,m 3], replay29)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 3, 2, 3, 4, 3], [([p 0,p 0,p 1,m 0,m 2,p 1,m 4,m 3,m 3,p 2,m 3,m 4,p 3], replay36)]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 2, 4, 3, 4, 3], [([p 0,p 0,m 1,p 0,m 2,m 1,m 3,m 3,p 2,p 4,m 3,p 4,p 3], replay37),
     ([p 0,p 0,m 1,p 0,p 2,m 1,m 3,m 3,m 2,p 4,m 3,p 4,p 3], replay38),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 3,p 2,m 4,p 3,m 4,p 3], replay31),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 3,p 2,m 4,p 3,m 4,p 3], replay31),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 3,m 2,m 4,p 3,m 4,p 3], replay31),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 3,m 2,m 4,p 3,m 4,p 3], replay31),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 3,p 2,p 4,m 3,p 4,m 3], replay31),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 3,p 2,p 4,m 3,p 4,m 3], replay31),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 3,m 2,p 4,m 3,p 4,m 3], replay31),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 3,m 2,p 4,m 3,p 4,m 3], replay31),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 3,p 2,m 4,p 3,m 4,m 3], replay31),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 3,p 2,m 4,p 3,m 4,m 3], replay26),
     ([p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 3,p 2,m 4,p 3,m 4,m 3], replay39),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,p 3,m 2,m 4,p 3,m 4,m 3], replay31),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,p 3,m 2,m 4,p 3,m 4,m 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,p 3,m 2,m 4,p 3,m 4,m 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,p 3,m 2,m 4,p 3,m 4,m 3], replay31),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 3,m 2,m 4,p 3,m 4,m 3], replay29)]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 3, 4], [([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 4,m 3,p 2,m 3,m 3,m 4], replay35)]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 2, 3, 4, 3, 4], [([p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 3,p 2,m 3,m 4,p 3,m 4], replay40)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 3, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3,m 3], replay31),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 2,p 4,m 3,m 3,m 3], replay26),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,m 3], replay31),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 2,p 4,m 3,m 3,m 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3,m 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,m 3,m 3], replay31)])]

def replayCodes32242_6 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 3, 3], [24213312039830, 24213312054471, 24215669987521, 24215670002162, 24239054446311, 24239054607241, 24241412379361, 24241412392671, 24241412540291, 24241412553601, 27637050328911, 27639408261961, 27662792868492, 27662792883133, 27662794493522, 27665150816183, 27665150830824, 27665152426572]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 3, 2, 3, 4, 3], [25043293536482]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 2, 4, 3, 4, 3], [24766767196711, 24766981540951, 25028499377102, 25028499391743, 25028713735983, 25028713750624, 27905174301390, 27905174316031, 27905388660271, 27905388674912, 28166906348681, 28166906509611, 28166927607292, 28167120692921, 28167120706231, 28167120853851, 28167120867161, 28167141951532]),
   ([0, 0, 1, 0, 2, 1, 3, 4, 3, 2, 3, 3, 4], [33887988985082]),
   ([0, 0, 1, 0, 2, 1, 3, 3, 2, 3, 4, 3, 4], [33660945727322]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 3, 3, 3], [27619885514662, 27619885675592, 27620099858902, 27620099872212, 27620100019832, 27620100033142])]

def replayTables32242_7 : List (List Nat × ShorteningTable 5) :=
  [([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 3, 3], [([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,p 4,m 3,p 4,p 3,p 3], replay41),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,p 4,m 3,p 4,p 3,p 3], replay41),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,p 4,p 3,p 3], replay41),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 4,m 3,p 4,p 3,p 3], replay41),
     ([p 0,p 0,m 1,p 0,m 2,m 1,m 3,m 2,m 4,p 3,m 4,p 3,p 3], replay42),
     ([p 0,p 0,m 1,m 0,p 2,p 1,p 3,p 2,p 4,m 3,p 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,p 0,m 2,p 1,p 3,p 2,p 4,m 3,p 4,m 3,m 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,p 3,p 2,p 4,m 3,p 4,m 3,m 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,p 3,p 2,p 4,m 3,p 4,m 3,m 3], replay41),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,p 2,p 4,m 3,p 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,p 0,p 2,p 1,p 3,m 2,p 4,m 3,p 4,m 3,m 3], replay26),
     ([p 0,p 0,p 1,p 0,p 2,m 1,p 3,m 2,p 4,m 3,p 4,m 3,m 3], replay41),
     ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,m 2,p 4,m 3,p 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,p 0,p 2,p 1,p 3,p 2,m 4,p 3,m 4,m 3,m 3], replay26),
     ([p 0,p 0,p 1,p 0,p 2,m 1,p 3,p 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,p 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,m 4,p 3,m 4,m 3,m 3], replay26),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,m 4,p 3,m 4,m 3,m 3], replay41),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,m 4,p 3,m 4,m 3,m 3], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,m 4,p 3,m 4,m 3,m 3], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,m 4,p 3,m 4,m 3,m 3], replay41)]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 3, 4, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,m 4,m 3,p 2,m 3,m 3,m 4,p 3], replay31),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,m 3,p 2,m 3,m 3,m 4,p 3], replay26),
     ([p 0,p 0,p 1,p 0,m 2,p 1,p 4,m 3,p 2,m 3,m 3,p 4,m 3], replay31)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 4, 3], [([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 3,p 4,m 3,p 4,p 3], replay41),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,m 3,p 4,m 3,p 4,p 3], replay43),
     ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay44),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay41),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay44),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay44),
     ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay41),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay41),
     ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,m 3,m 4,p 3,m 4,p 3], replay41),
     ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 2,p 3,p 4,m 3,p 4,m 3], replay44),
     ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 2,p 3,p 4,m 3,p 4,m 3], replay41),
     ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 3,p 4,m 3,p 4,m 3], replay41),
     ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 2,p 3,p 4,m 3,p 4,m 3], replay44),
     ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 3,p 4,m 3,p 4,m 3], replay41),
     ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,p 2,m 3,p 4,m 3,p 4,m 3], replay41),
     ([p 0,p 0,m 1,p 0,p 2,m 1,p 3,m 2,p 3,m 4,p 3,m 4,m 3], replay43),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 3,m 4,p 3,m 4,m 3], replay41),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,m 3,m 4,p 3,m 4,m 3], replay26)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 3, 4], [([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,p 4,m 3,m 3,m 3,p 4], replay41),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,p 4,m 3,m 3,m 3,p 4], replay26),
     ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,p 4,m 3,m 3,m 3,p 4], replay41),
     ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,p 4,m 3,m 3,m 3,p 4], replay26),
     ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,m 3,m 3,p 4], replay29),
     ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,p 4,m 3,m 3,m 3,p 4], replay41)]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 4, 3, 4], [([p 0,p 0,p 1,p 0,m 2,p 1,m 3,p 2,m 3,m 3,p 4,m 3,p 4], replay41),
     ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 3,m 3,m 4,p 3,m 4], replay41),
     ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,m 3,m 3,m 4,p 3,m 4], replay26)])]

def replayCodes32242_7 : List (List Nat × List Nat) :=
  [([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 3, 3], [24220522293100, 24220522307741, 24220541780271, 24220541794912, 24244335629372, 27644260407820, 27644260421130, 27644260568750, 27644260582060, 27644262192570, 27644279893660, 27644280054590, 27644281665100, 27668054242280, 27668054403210, 27668054404662, 27668054419303, 27668056029813, 27668056190743, 27668073891833, 27668073906474, 27668075502343, 27668075515653, 27668075663273, 27668075676583]),
   ([0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 3, 4, 3], [25049724303033, 25049724463963, 27902839236130]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 4, 3], [24767351652121, 24767351813051, 25029083831060, 25029083831181, 25029083844491, 25029083992111, 25029083992232, 25029084005421, 25029084006873, 27905583385450, 27905583385571, 27905583531981, 27905583546501, 27905583546622, 27905780027390, 28167315724351, 28167512222543, 28167512383473]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 3, 3, 4], [30756753146142, 30756753307072, 30756772618672, 30756772631982, 30756772779602, 30756772792912]),
   ([0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 4, 3, 4], [30782476210410, 33661530342573, 33661530503503])]

end Jones.ThirteenCrossing.HintedProfiles
