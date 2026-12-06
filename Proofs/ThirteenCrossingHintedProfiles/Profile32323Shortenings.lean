import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path32323_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 2, .cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path32323_1 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 4 true, .fixed 5 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid
   0 0 0], .trim 1 true]

private def path32323_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1 true]

private def path32323_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1 true]

private def path32323_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path32323_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0
   6], .trim 1 true]

private def path32323_6 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 12, .braid 1 1 1, .cycle 2, .exposeCycle 3,
   .braid 1 2 4, .cycle 1, .braid 0 0 4], .trim 1 false]

private def path32323_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 1 1 1], .flype 10 2 6 true, .fixed 5 [.cycle 2, .braid 0 0 0, .cycle
   4, .braid 0 0 5, .cycle 6, .braid 0 1 1, .cycle 9, .cancel 0 3]]

private def path32323_8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 1 1 1, .cycle 2, .braid 1 1 6, .cycle 1, .braid 0 0 6], .trim 1 true]

private def path32323_9 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .exposeCycle 2, .exposeCycle 2, .cycle 1,
   .braid 0 0 5, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path32323_10 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .braid 2 2 2, .cycle 2, .exposeCycle 4,
   .cycle 2, .braid 0 1 3, .cycle 11, .braid 1 1 1], .trim 1 false]

private def path32323_11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 1 1 1], .flype 10 2 6 true, .fixed 5 [.cycle 2, .braid 0 0 0, .cycle
   4, .braid 0 0 5, .cycle 5, .braid 0 2 2, .cycle 10, .cancel 0 2]]

private def path32323_12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]

private def path32323_13 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 12, .braid 1 1 1, .cycle 2, .exposeCycle 3,
   .braid 1 2 5, .cycle 1, .braid 0 0 5], .trim 1 false]

private def path32323_14 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]

private def path32323_15 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.braid 0 0 0, .cycle 11, .braid 2 2 2, .cycle 2, .exposeCycle 4,
   .cycle 2, .braid 0 1 4, .cycle 11, .braid 1 1 1], .trim 1 false]

private def path32323_16 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
   0 0 0], .trim 1 true]

private def path32323_17 : List BraidMarkovReplay.Edit :=
  [.flype 8 2 4 false, .fixed 5 [.cycle 12, .exposeCycle 6, .cycle 12, .exposeCycle 2, .braid 1 1
   1, .cycle 10, .braid 1 1 1, .cycle 8, .cancel 0 4]]

private def path32323_18 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0
   8], .trim 1 true]

private def path32323_19 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7, .exposeCycle 6, .cycle 12, .exposeCycle 2, .braid 1 1 1, .cycle 10, .braid 1
   1 1, .cycle 8, .cancel 0 4]]

private def path32323_20 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle
   3,.cancel 0 0, .cycle 4,.cycle 2,.insert 3 .negative,.cycle 13, .cycle 4], .flype 0 2 3 false,
   .fixed 5 [.cycle 15, .cycle 2,.insert 4 .negative,.cycle 15, .cycle 16,.braid 0 0 0,.cycle
   2,.cancel 0 0,.cycle 13, .cycle 2], .flype 0 3 13 false, .fixed 5 [.cycle 15, .cycle 13,.cycle
   2,.insert 4 .negative,.cycle 15, .cycle 3,.cancel 0 0, .cycle 7,.braid 0 0 0,.cycle
   2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 4,.insert 3 .positive,.cycle 13,.cycle 5,.insert 2
   .positive,.cycle 14,.cycle 3,.braid 0 0 0,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18,.cycle
   3,.exposeCycle 1,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18,
   .cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 18,.cycle 17,.cycle 4,.insert 3
   .positive,.cycle 17,.cycle 5,.insert 2 .positive,.cycle 18,.cycle 3,.braid 0 0 0,.cycle
   20,.cycle 1,.braid 0 0 0,.cycle 22,.cycle 3,.exposeCycle 1,.cycle 22,.cycle 20,.exposeCycle
   1,.cycle 22,.cycle 1,.braid 0 0 0,.cycle 22, .cycle 23,.insert 4 .positive,.cycle 2,.cycle
   24,.insert 3 .positive,.cycle 3,.cycle 25,.insert 2 .positive,.cycle 4,.cycle 26,.insert 1
   .positive,.cycle 5,.cycle 27,.insert 0 .positive,.cycle 6,.cycle 28,.cycle 27,.cancel 0 0,.cycle
   4,.cycle 26,.cancel 0 0,.cycle 3,.cycle 29,.insert 2 .positive,.cycle 2,.cycle 30,.insert 1
   .positive,.cycle 3,.cycle 28,.exposeCycle 1,.cycle 32,.cycle 5,.cycle 26,.braid 0 0 0,.cycle
   7,.cycle 28,.braid 0 0 0,.cycle 5,.cycle 27,.exposeCycle 1,.cycle 32,.cycle 6,.cycle
   22,.exposeCycle 1,.cycle 32,.cycle 11,.cycle 23,.braid 0 0 0,.cycle 10,.cycle 25,.exposeCycle
   1,.cycle 32,.cycle 8,.cycle 26,.exposeCycle 1,.cycle 32,.cycle 7,.cycle 21,.exposeCycle 1,.cycle
   32,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 32,.cycle 11,.cycle 23,.braid 0 0 0,.cycle
   10,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 32,.cycle
   13,.cycle 21,.braid 0 0 0,.cycle 12,.cycle 23,.exposeCycle 1,.cycle 32,.cycle 10,.cycle
   24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle
   20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle
   22,.braid 0 0 0,.cycle 11,.cycle 18,.exposeCycle 1,.cycle 32,.cycle 15,.cycle 17,.exposeCycle
   1,.cycle 32,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 32,.cycle 17,.cycle 19,.exposeCycle
   1,.cycle 32,.cycle 14,.cycle 18,.exposeCycle 1,.cycle 32,.cycle 15,.cycle 17,.exposeCycle
   1,.cycle 32,.cycle 16,.cycle 20,.braid 0 0 0,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 32,.cycle
   11,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle 20,.braid 0 0 0,.cycle 13,.cycle
   18,.braid 0 0 0,.cycle 15,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 15,.cancel 0
   0,.cycle 16,.cycle 19,.insert 3 .positive,.cycle 14,.cycle 20,.insert 2 .positive,.cycle
   15,.cycle 21,.insert 1 .positive,.cycle 16,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle
   19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
   15,.braid 0 0 0,.cycle 22,.cycle 17,.braid 0 0 0,.cycle 20,.cycle 19,.braid 0 0 0,.cycle
   18,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 16,.exposeCycle 1,.cycle 36,.cycle
   21,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 12,.braid 0 0 0,.cycle 25,.cycle
   11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle
   12,.braid 0 0 0,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle 14,.exposeCycle
   1,.cycle 36,.cycle 23,.cycle 16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 15,.exposeCycle
   1,.cycle 36,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 27,.cycle 12,.exposeCycle 1,.cycle 36,.cycle
   25,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 36,.cycle
   23,.cycle 9,.cancel 0 0,.cycle 26,.cycle 8,.cancel 0 0,.cycle 25,.cycle 11,.insert 2
   .positive,.cycle 24,.cycle 12,.insert 1 .positive,.cycle 25,.cycle 10,.exposeCycle 1,.cycle
   36,.cycle 27,.cycle 8,.braid 0 0 0,.cycle 29,.cycle 10,.braid 0 0 0,.cycle 27,.cycle
   9,.exposeCycle 1,.cycle 36,.cycle 28,.cycle 4,.cancel 0 0,.cycle 31,.cycle 3,.cancel 0 0,.cycle
   30,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0 0,.cycle 5,.braid 0 0
   0,.cycle 2], .trim 26 false, .fixed 4 [.cycle 1,.cycle 24,.cancel 0 0,.cycle 24,.insert 0
   .negative,.cycle 2,.cycle 25,.insert 1 .negative,.cycle 3,.cycle 26,.insert 2 .negative,.cycle
   4,.cycle 27,.insert 3 .negative,.cycle 5,.cycle 28,.cycle 24,.braid 0 0 0,.cycle 8,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle
   24,.braid 0 0 0,.cycle 8,.cycle 27,.cancel 0 0,.cycle 3,.cycle 26,.cancel 0 0,.cycle 2,.cycle
   25,.cancel 0 0,.cycle 1,.cycle 25,.insert 2 .negative,.cycle 3,.cycle 26,.insert 3
   .negative,.cycle 4,.cycle 19,.braid 0 0 0,.cycle 11,.cycle 18,.exposeCycle 1,.cycle 29,.cycle
   12,.cycle 21,.exposeCycle 1,.cycle 29,.cycle 9,.cycle 19,.braid 0 0 0,.cycle 11,.cycle
   22,.cancel 0 0,.cycle 6,.cycle 21,.cancel 0 0,.cycle 5,.cycle 20,.cancel 0 0,.cycle 4,.cycle
   20,.insert 2 .negative,.cycle 6,.cycle 21,.insert 3 .negative,.cycle 7,.cycle 17,.exposeCycle
   1,.cycle 27,.cycle 11,.cycle 18,.exposeCycle 1,.cycle 27,.cycle 10,.cycle 19,.braid 0 0 0,.cycle
   9,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle 11,.cycle
   19,.exposeCycle 1,.cycle 27,.cycle 9,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle
   16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle 11,.cycle 14,.braid 0 0
   0,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.exposeCycle 1,.cycle
   27,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 27,.cycle 15,.cycle 14,.braid 0 0 0,.cycle
   14,.cycle 12,.braid 0 0 0,.cycle 16,.cycle 11,.exposeCycle 1,.cycle 27,.cycle 17,.cycle
   14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle
   15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 12,.braid 0 0 0,.cycle 16,.cycle 14,.exposeCycle
   1,.cycle 27,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 22,.cycle 5,.exposeCycle 1,.cycle 27,.cycle
   23,.cycle 4,.exposeCycle 1,.cycle 27,.cycle 24,.cycle 8,.exposeCycle 1,.cycle 27,.cycle
   20,.cycle 6,.braid 0 0 0,.cycle 22,.cycle 5,.exposeCycle 1,.cycle 27,.cycle 23,.cycle
   9,.exposeCycle 1,.cycle 27,.cycle 19,.cycle 8,.exposeCycle 1,.cycle 27,.cycle 20,.cycle 6,.braid
   0 0 0,.cycle 22,.cycle 10,.cancel 0 0,.cycle 16,.cycle 9,.cancel 0 0,.cycle 15,.cycle 8,.cancel
   0 0,.cycle 14,.cycle 7,.cancel 0 0,.cycle 13,.cycle 7,.insert 3 .negative,.cycle 15,.cycle
   3,.cancel 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 16,.cycle 1,.cancel 0 0,.cycle 15,.cancel 0
   0], .fixed 4 [.cycle 11,.cycle 2,.cancel 0 0,.cycle 10]]

private def path32323_21 : List BraidMarkovReplay.Edit :=
  [.flype 0 2 3 true, .fixed 5 [.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle
   3,.cancel 0 0, .cycle 4,.cycle 2,.insert 3 .negative,.cycle 13, .cycle 4,.cycle 2,.insert 4
   .negative,.cycle 15, .cycle 16,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 2], .flype 0
   3 13 false, .fixed 5 [.cycle 15, .cycle 13,.cycle 2,.insert 4 .negative,.cycle 15, .cycle
   3,.cancel 0 0, .cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle
   4,.insert 3 .positive,.cycle 13,.cycle 5,.insert 2 .positive,.cycle 14,.cycle 3,.braid 0 0
   0,.cycle 16,.cycle 1,.braid 0 0 0,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 18,.cycle
   16,.exposeCycle 1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18, .cycle 5,.braid 0 0 0,.cycle
   2,.exposeCycle 1,.cycle 18,.cycle 17,.cycle 4,.insert 3 .positive,.cycle 17,.cycle 5,.insert 2
   .positive,.cycle 18,.cycle 3,.braid 0 0 0,.cycle 20,.cycle 1,.braid 0 0 0,.cycle 22,.cycle
   3,.exposeCycle 1,.cycle 22,.cycle 20,.exposeCycle 1,.cycle 22,.cycle 1,.braid 0 0 0,.cycle 22,
   .cycle 23,.insert 4 .positive,.cycle 2,.cycle 24,.insert 3 .positive,.cycle 3,.cycle 25,.insert
   2 .positive,.cycle 4,.cycle 26,.insert 1 .positive,.cycle 5,.cycle 27,.insert 0 .positive,.cycle
   6,.cycle 28,.cycle 27,.cancel 0 0,.cycle 4,.cycle 26,.cancel 0 0,.cycle 3,.cycle 29,.insert 2
   .positive,.cycle 2,.cycle 30,.insert 1 .positive,.cycle 3,.cycle 28,.exposeCycle 1,.cycle
   32,.cycle 5,.cycle 26,.braid 0 0 0,.cycle 7,.cycle 28,.braid 0 0 0,.cycle 5,.cycle
   27,.exposeCycle 1,.cycle 32,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 32,.cycle 11,.cycle
   23,.braid 0 0 0,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 32,.cycle 8,.cycle 26,.exposeCycle
   1,.cycle 32,.cycle 7,.cycle 21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle 22,.exposeCycle
   1,.cycle 32,.cycle 11,.cycle 23,.braid 0 0 0,.cycle 10,.cycle 25,.exposeCycle 1,.cycle 32,.cycle
   8,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 21,.braid 0 0 0,.cycle 12,.cycle
   23,.exposeCycle 1,.cycle 32,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle
   19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle 20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle
   21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle 22,.braid 0 0 0,.cycle 11,.cycle 18,.exposeCycle
   1,.cycle 32,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 32,.cycle 16,.cycle 16,.exposeCycle
   1,.cycle 32,.cycle 17,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle 18,.exposeCycle
   1,.cycle 32,.cycle 15,.cycle 17,.exposeCycle 1,.cycle 32,.cycle 16,.cycle 20,.braid 0 0 0,.cycle
   13,.cycle 22,.exposeCycle 1,.cycle 32,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 32,.cycle
   14,.cycle 20,.braid 0 0 0,.cycle 13,.cycle 18,.braid 0 0 0,.cycle 15,.cycle 20,.exposeCycle
   1,.cycle 32,.cycle 13,.cycle 15,.cancel 0 0,.cycle 16,.cycle 19,.insert 3 .positive,.cycle
   14,.cycle 20,.insert 2 .positive,.cycle 15,.cycle 21,.insert 1 .positive,.cycle 16,.cycle
   18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 19,.exposeCycle 1,.cycle 36,.cycle 18,.cycle
   17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle 15,.braid 0 0 0,.cycle 22,.cycle 17,.braid 0 0
   0,.cycle 20,.cycle 19,.braid 0 0 0,.cycle 18,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle
   16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
   12,.braid 0 0 0,.cycle 25,.cycle 11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle 14,.exposeCycle
   1,.cycle 36,.cycle 23,.cycle 12,.braid 0 0 0,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 36,.cycle
   22,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 16,.exposeCycle 1,.cycle 36,.cycle
   21,.cycle 15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 27,.cycle
   12,.exposeCycle 1,.cycle 36,.cycle 25,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle
   14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 9,.cancel 0 0,.cycle 26,.cycle 8,.cancel 0 0,.cycle
   25,.cycle 11,.insert 2 .positive,.cycle 24,.cycle 12,.insert 1 .positive,.cycle 25,.cycle
   10,.exposeCycle 1,.cycle 36,.cycle 27,.cycle 8,.braid 0 0 0,.cycle 29,.cycle 10,.braid 0 0
   0,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 36,.cycle 28,.cycle 4,.cancel 0 0,.cycle 31,.cycle
   3,.cancel 0 0,.cycle 30,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0
   0,.cycle 5,.braid 0 0 0,.cycle 2], .trim 26 false, .fixed 4 [.cycle 1,.cycle 24,.cancel 0
   0,.cycle 24,.insert 0 .negative,.cycle 2,.cycle 25,.insert 1 .negative,.cycle 3,.cycle
   26,.insert 2 .negative,.cycle 4,.cycle 27,.insert 3 .negative,.cycle 5,.cycle 28,.cycle
   24,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 26,.exposeCycle
   1,.cycle 31,.cycle 6,.cycle 24,.braid 0 0 0,.cycle 8,.cycle 27,.cancel 0 0,.cycle 3,.cycle
   26,.cancel 0 0,.cycle 2,.cycle 25,.cancel 0 0,.cycle 1,.cycle 25,.insert 2 .negative,.cycle
   3,.cycle 26,.insert 3 .negative,.cycle 4,.cycle 19,.braid 0 0 0,.cycle 11,.cycle 18,.exposeCycle
   1,.cycle 29,.cycle 12,.cycle 21,.exposeCycle 1,.cycle 29,.cycle 9,.cycle 19,.braid 0 0 0,.cycle
   11,.cycle 22,.cancel 0 0,.cycle 6,.cycle 21,.cancel 0 0,.cycle 5,.cycle 20,.cancel 0 0,.cycle
   4,.cycle 20,.insert 2 .negative,.cycle 6,.cycle 21,.insert 3 .negative,.cycle 7,.cycle
   17,.exposeCycle 1,.cycle 27,.cycle 11,.cycle 18,.exposeCycle 1,.cycle 27,.cycle 10,.cycle
   19,.braid 0 0 0,.cycle 9,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0
   0,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 27,.cycle 9,.cycle 15,.exposeCycle 1,.cycle
   27,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle
   11,.cycle 14,.braid 0 0 0,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 27,.cycle 12,.cycle
   17,.exposeCycle 1,.cycle 27,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 27,.cycle 15,.cycle
   14,.braid 0 0 0,.cycle 14,.cycle 12,.braid 0 0 0,.cycle 16,.cycle 11,.exposeCycle 1,.cycle
   27,.cycle 17,.cycle 14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle 16,.exposeCycle 1,.cycle
   27,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 12,.braid 0 0 0,.cycle
   16,.cycle 14,.exposeCycle 1,.cycle 27,.cycle 14,.cycle 6,.braid 0 0 0,.cycle 22,.cycle
   5,.exposeCycle 1,.cycle 27,.cycle 23,.cycle 4,.exposeCycle 1,.cycle 27,.cycle 24,.cycle
   8,.exposeCycle 1,.cycle 27,.cycle 20,.cycle 6,.braid 0 0 0,.cycle 22,.cycle 5,.exposeCycle
   1,.cycle 27,.cycle 23,.cycle 9,.exposeCycle 1,.cycle 27,.cycle 19,.cycle 8,.exposeCycle 1,.cycle
   27,.cycle 20,.cycle 6,.braid 0 0 0,.cycle 22,.cycle 10,.cancel 0 0,.cycle 16,.cycle 9,.cancel 0
   0,.cycle 15,.cycle 8,.cancel 0 0,.cycle 14,.cycle 7,.cancel 0 0,.cycle 13,.cycle 7,.insert 3
   .negative,.cycle 15,.cycle 3,.cancel 0 0,.cycle 17,.cycle 2,.cancel 0 0,.cycle 16,.cycle
   1,.cancel 0 0,.cycle 15,.cancel 0 0], .fixed 4 [.cycle 11,.cycle 2,.cancel 0 0,.cycle 10]]

private def shortenings32323 : ShorteningTable 5 :=
  [([p 0,p 0,p 2,p 1,p 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,m 4], path32323_0),
   ([p 0,p 0,p 2,m 1,m 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,m 4], path32323_0),
   ([p 0,p 0,m 2,p 1,p 0,m 2,p 1,m 4,p 3,p 2,m 4,p 3,m 4], path32323_0),
   ([p 0,p 0,m 2,p 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,p 3,m 4], path32323_1),
   ([p 0,p 0,p 1,p 0,m 4,p 3,p 2,m 4,p 3,m 2,p 1,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 4,p 3,p 2,m 4,p 3,m 2,p 1,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,p 0,p 3,p 2,m 4,p 3,m 2,p 1,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,p 3,p 2,m 4,p 3,m 2,p 1,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,m 4,p 3,p 2,p 1,m 4,m 4,p 3,m 2], path32323_4),
   ([p 0,p 0,m 1,m 0,m 2,m 4,p 3,p 2,p 1,m 4,m 4,p 3,m 2], path32323_4),
   ([p 0,p 0,p 1,m 0,m 2,m 4,p 3,p 2,m 1,m 4,m 4,p 3,m 2], path32323_5),
   ([p 0,p 0,p 1,p 0,m 2,m 4,p 3,p 2,p 1,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,m 4,p 3,p 2,p 1,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 4,p 3,p 2,m 1,m 4,p 3,m 2,m 4], path32323_5),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,m 1,p 4,p 4,m 3,p 2,p 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,p 1,p 4,p 4,m 3,m 2,p 4], path32323_6),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,p 1,p 4,p 4,m 3,m 2,p 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,m 1,p 4,p 4,m 3,m 2,p 4], path32323_6),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,m 1,p 4,p 4,m 3,m 2,p 4], path32323_2),
   ([p 0,p 0,p 1,m 0,p 2,m 3,p 2,p 1,m 4,m 4,p 3,p 2,m 4], path32323_6),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,p 1,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,p 0,m 2,m 3,p 2,p 1,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,m 3,p 2,p 1,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 3,m 2,p 1,m 4,m 4,p 3,p 2,m 4], path32323_7),
   ([p 0,p 0,p 1,m 0,p 2,m 3,p 2,m 1,m 4,m 4,p 3,p 2,m 4], path32323_6),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,m 1,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 3,p 2,m 1,m 4,m 4,p 3,p 2,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,m 2,p 3,p 2,p 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,p 3,p 2,p 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,p 0,p 2,m 3,p 2,p 1,m 4,m 4,p 3,m 2,m 4], path32323_9),
   ([p 0,p 0,m 1,p 0,m 2,m 3,p 2,p 1,m 4,m 4,p 3,m 2,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,p 2,m 3,m 2,p 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,p 2,m 3,m 2,p 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,p 3,p 2,m 1,m 4,m 4,p 3,m 2,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,p 2,m 3,p 2,m 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,m 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,p 0,m 2,m 3,p 2,m 1,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,p 2,m 3,m 2,m 1,m 4,m 4,p 3,m 2,m 4], path32323_8),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,m 1,p 4,m 3,p 2,p 4,p 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,p 1,p 4,m 3,m 2,p 4,p 4], path32323_10),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,p 1,p 4,m 3,m 2,p 4,p 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,m 1,p 4,m 3,m 2,p 4,p 4], path32323_10),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,m 1,p 4,m 3,m 2,p 4,p 4], path32323_3),
   ([p 0,p 0,p 1,m 0,p 2,m 3,p 2,p 1,m 4,p 3,p 2,m 4,m 4], path32323_10),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,p 1,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,m 3,p 2,p 1,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,m 2,m 3,p 2,p 1,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,m 3,m 2,p 1,m 4,p 3,p 2,m 4,m 4], path32323_11),
   ([p 0,p 0,p 1,m 0,p 2,m 3,p 2,m 1,m 4,p 3,p 2,m 4,m 4], path32323_10),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,m 1,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,m 3,p 2,m 1,m 4,p 3,p 2,m 4,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,m 2,p 3,p 2,p 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,m 2,p 3,p 2,p 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,p 0,p 2,m 3,p 2,p 1,m 4,p 3,m 2,m 4,m 4], path32323_9),
   ([p 0,p 0,m 1,p 0,m 2,m 3,p 2,p 1,m 4,p 3,m 2,m 4,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,p 2,m 3,m 2,p 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,p 2,m 3,m 2,p 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,p 3,p 2,m 1,m 4,p 3,m 2,m 4,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,p 2,m 3,p 2,m 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,m 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,m 3,p 2,m 1,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,p 2,m 3,m 2,m 1,m 4,p 3,m 2,m 4,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,p 2,m 4,p 3,m 2,p 1,m 2,m 4,m 4,p 3], path32323_12),
   ([p 0,p 0,m 1,m 0,p 2,m 4,p 3,m 2,p 1,m 2,m 4,m 4,p 3], path32323_12),
   ([p 0,p 0,p 1,p 0,p 2,m 4,p 3,m 2,p 1,m 2,m 4,p 3,m 4], path32323_12),
   ([p 0,p 0,m 1,m 0,p 2,m 4,p 3,m 2,p 1,m 2,m 4,p 3,m 4], path32323_12),
   ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,p 1,m 2,p 4,p 4,m 3,p 4], path32323_13),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,p 1,m 2,p 4,p 4,m 3,p 4], path32323_14),
   ([p 0,p 0,p 1,m 0,p 2,m 3,p 2,m 1,p 2,m 4,m 4,p 3,m 4], path32323_13),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,m 1,p 2,m 4,m 4,p 3,m 4], path32323_14),
   ([p 0,p 0,p 1,p 0,p 2,p 3,m 2,p 1,m 2,m 4,m 4,p 3,m 4], path32323_14),
   ([p 0,p 0,m 1,m 0,p 2,p 3,m 2,p 1,m 2,m 4,m 4,p 3,m 4], path32323_14),
   ([p 0,p 0,m 1,p 0,p 2,m 3,m 2,p 1,m 2,m 4,m 4,p 3,m 4], path32323_8),
   ([p 0,p 0,p 1,m 0,m 2,p 3,m 2,p 1,m 2,p 4,m 3,p 4,p 4], path32323_15),
   ([p 0,p 0,m 1,m 0,m 2,p 3,m 2,p 1,m 2,p 4,m 3,p 4,p 4], path32323_14),
   ([p 0,p 0,p 1,m 0,p 2,m 3,p 2,m 1,p 2,m 4,p 3,m 4,m 4], path32323_15),
   ([p 0,p 0,m 1,m 0,p 2,m 3,p 2,m 1,p 2,m 4,p 3,m 4,m 4], path32323_14),
   ([p 0,p 0,p 1,p 0,p 2,p 3,m 2,p 1,m 2,m 4,p 3,m 4,m 4], path32323_14),
   ([p 0,p 0,m 1,m 0,p 2,p 3,m 2,p 1,m 2,m 4,p 3,m 4,m 4], path32323_14),
   ([p 0,p 0,m 1,p 0,p 2,m 3,m 2,p 1,m 2,m 4,p 3,m 4,m 4], path32323_8),
   ([p 0,p 0,p 1,p 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,p 0,p 3,m 2,p 1,m 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,p 3,m 2,p 1,m 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 4,p 3,p 2,m 4,m 4,p 3,m 2], path32323_4),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,p 3,p 2,m 4,m 4,p 3,m 2], path32323_4),
   ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,m 4,p 3,m 2], path32323_16),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 4,p 3,p 2,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 4,p 3,p 2,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,p 3,m 2,m 4], path32323_16),
   ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 2,p 4,p 4,m 3,m 2,p 4], path32323_17),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 2,p 4,p 4,m 3,m 2,p 4], path32323_2),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 4,p 4,m 3,m 2,p 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 2,p 4,p 4,m 3,m 2,p 4], path32323_16),
   ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 4,p 4,m 3,m 2,p 4], path32323_2),
   ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_18),
   ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_16),
   ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_18),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 2,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 2,m 4,m 4,p 3,p 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 2,m 4,m 4,p 3,p 2,m 4], path32323_16),
   ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_16),
   ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_16),
   ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_18),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,m 4,m 4,p 3,m 2,m 4], path32323_2),
   ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 2,m 4,m 4,p 3,m 2,m 4], path32323_18),
   ([p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 2,p 4,m 3,m 2,p 4,p 4], path32323_19),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 2,p 4,m 3,m 2,p 4,p 4], path32323_3),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 4,m 3,m 2,p 4,p 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 2,p 4,m 3,m 2,p 4,p 4], path32323_16),
   ([p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 4,m 3,m 2,p 4,p 4], path32323_3),
   ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_18),
   ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_16),
   ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_18),
   ([p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 3,m 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 2,m 4,p 3,p 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 2,m 4,p 3,p 2,m 4,m 4], path32323_16),
   ([p 0,p 0,p 1,p 0,m 2,p 1,p 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_16),
   ([p 0,p 0,p 1,p 0,p 2,p 1,m 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_16),
   ([p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_18),
   ([p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 2,m 4,p 3,m 2,m 4,m 4], path32323_3),
   ([p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 2,m 4,p 3,m 2,m 4,m 4], path32323_18),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,m 4,m 4,p 3,p 2,m 4,p 3], path32323_3),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 4,m 4,p 3,p 2,m 4,p 3], path32323_3),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,m 4,p 3,p 2,m 4,m 4,p 3], path32323_12),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 4,p 3,p 2,m 4,m 4,p 3], path32323_12),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,m 4,p 3,p 2,m 4,p 3,m 4], path32323_12),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 4,p 3,p 2,m 4,p 3,m 4], path32323_12),
   ([p 0,p 0,p 1,m 0,m 2,p 1,m 2,p 3,m 2,p 4,p 4,m 3,p 4], path32323_20),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 3,m 2,p 4,p 4,m 3,p 4], path32323_14),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,p 3,p 2,m 4,m 4,p 3,m 4], path32323_14),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 3,p 2,m 4,m 4,p 3,m 4], path32323_14),
   ([p 0,p 0,p 1,m 0,p 2,m 1,p 2,m 3,p 2,m 4,m 4,p 3,m 4], path32323_18),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 3,p 2,m 4,m 4,p 3,m 4], path32323_14),
   ([p 0,p 0,m 1,p 0,m 2,p 1,m 2,m 3,p 2,m 4,m 4,p 3,m 4], path32323_16),
   ([p 0,p 0,p 1,m 0,m 2,p 1,m 2,p 3,m 2,p 4,m 3,p 4,p 4], path32323_21),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 3,m 2,p 4,m 3,p 4,p 4], path32323_14),
   ([p 0,p 0,p 1,p 0,m 2,p 1,m 2,p 3,p 2,m 4,p 3,m 4,m 4], path32323_14),
   ([p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 3,p 2,m 4,p 3,m 4,m 4], path32323_14),
   ([p 0,p 0,p 1,m 0,p 2,m 1,p 2,m 3,p 2,m 4,p 3,m 4,m 4], path32323_18),
   ([p 0,p 0,m 1,m 0,p 2,m 1,p 2,m 3,p 2,m 4,p 3,m 4,m 4], path32323_14),
   ([p 0,p 0,m 1,p 0,m 2,p 1,m 2,m 3,p 2,m 4,p 3,m 4,m 4], path32323_16)]

private theorem shortenings32323_checked : checkShorteningTable shortenings32323 = true := by
  decide +kernel

def finish32323 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings32323 w

theorem finish32323_sound (w : BraidWord 5) (accepted : finish32323 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings32323 shortenings32323_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
