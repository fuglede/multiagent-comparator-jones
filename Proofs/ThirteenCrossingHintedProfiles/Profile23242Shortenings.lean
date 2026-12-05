import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path23242_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 3, .braid 0 0
   0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def path23242_1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .braid 4 4 4, .cycle 6, .braid 0 0 0, .cycle 12, .exposeCycle 1,
   .braid 0 0 8], .trim 1 true]

private def path23242_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11, .braid 0 0 4, .cycle 10, .braid 0 0 1, .cycle 9, .cancel 0 3]]

private def path23242_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .exposeCycle 4, .cycle 3, .braid 0 0 0, .cycle 12,
   .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def path23242_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .exposeCycle 4, .cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1,
   .braid 0 0 8], .trim 1 true]

private def path23242_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 4, .cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8],
   .trim 1 true]

private def path23242_6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0 8], .trim 1 true]

private def path23242_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 2,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 4,.exposeCycle 1,.cycle 14, .cycle
   10,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 11, .cycle 2], .flype 0 2 11 false, .fixed 5 [.cycle
   13, .cycle 11,.cycle 2,.insert 4 .negative,.cycle 13, .cycle 3,.cancel 0 0, .insert 3 .negative,
   .cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 4,.insert 2
   .positive,.cycle 13,.cycle 5,.insert 1 .positive,.cycle 14,.cycle 3,.braid 0 0 0,.cycle
   16,.cycle 1,.braid 0 0 0,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.exposeCycle
   1,.cycle 18,.cycle 1,.braid 0 0 0,.cycle 18, .cycle 5,.cycle 2,.exposeCycle 1,.cycle 18,.cycle
   17,.cycle 1,.exposeCycle 1,.cycle 18,.cycle 18,.exposeCycle 1,.cycle 18, .cycle 1,.braid 0 0
   0,.cycle 2,.exposeCycle 1,.cycle 18,.cycle 17,.cycle 1,.exposeCycle 1,.cycle 18,.cycle
   18,.exposeCycle 1,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 18,.cycle 16,.cycle 4,.exposeCycle
   1,.cycle 18,.cycle 15,.cycle 6,.insert 2 .positive,.cycle 15,.cycle 7,.insert 1 .positive,.cycle
   16,.cycle 5,.braid 0 0 0,.cycle 18,.cycle 4,.exposeCycle 1,.cycle 22,.cycle 19,.cycle
   5,.exposeCycle 1,.cycle 22,.cycle 18,.cycle 2,.braid 0 0 0,.cycle 21,.cycle 4,.exposeCycle
   1,.cycle 22,.cycle 19,.cycle 1,.exposeCycle 1,.cycle 22,.cycle 22,.cycle 2,.braid 0 0 0,.cycle
   21, .cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 22,.cycle 21,.cycle 4,.insert 2
   .positive,.cycle 21,.cycle 5,.insert 1 .positive,.cycle 22,.cycle 3,.braid 0 0 0,.cycle
   24,.cycle 1,.braid 0 0 0,.cycle 26,.cycle 3,.exposeCycle 1,.cycle 26,.cycle 24,.exposeCycle
   1,.cycle 26,.cycle 1,.braid 0 0 0,.cycle 26, .cycle 27,.insert 4 .positive,.cycle 2,.cycle
   28,.insert 3 .positive,.cycle 3,.cycle 29,.insert 2 .positive,.cycle 4,.cycle 30,.insert 1
   .positive,.cycle 5,.cycle 31,.insert 0 .positive,.cycle 6,.cycle 32,.cycle 31,.cancel 0 0,.cycle
   4,.cycle 30,.cancel 0 0,.cycle 3,.cycle 29,.cancel 0 0,.cycle 2,.cycle 31,.insert 1
   .positive,.cycle 2,.cycle 29,.braid 0 0 0,.cycle 4,.cycle 30,.insert 4 .positive,.cycle 5,.cycle
   31,.insert 3 .positive,.cycle 6,.cycle 32,.insert 2 .positive,.cycle 7,.cycle 33,.insert 1
   .positive,.cycle 8,.cycle 29,.exposeCycle 1,.cycle 40,.cycle 12,.cycle 30,.exposeCycle 1,.cycle
   40,.cycle 11,.cycle 31,.exposeCycle 1,.cycle 40,.cycle 10,.cycle 28,.exposeCycle 1,.cycle
   40,.cycle 13,.cycle 29,.exposeCycle 1,.cycle 40,.cycle 12,.cycle 27,.exposeCycle 1,.cycle
   40,.cycle 14,.cycle 25,.braid 0 0 0,.cycle 16,.cycle 27,.braid 0 0 0,.cycle 14,.cycle 29,.braid
   0 0 0,.cycle 12,.cycle 31,.braid 0 0 0,.cycle 10,.cycle 30,.exposeCycle 1,.cycle 40,.cycle
   11,.cycle 28,.exposeCycle 1,.cycle 40,.cycle 13,.cycle 29,.exposeCycle 1,.cycle 40,.cycle
   12,.cycle 26,.exposeCycle 1,.cycle 40,.cycle 15,.cycle 27,.exposeCycle 1,.cycle 40,.cycle
   14,.cycle 28,.exposeCycle 1,.cycle 40,.cycle 13,.cycle 23,.braid 0 0 0,.cycle 18,.cycle
   22,.exposeCycle 1,.cycle 40,.cycle 19,.cycle 21,.exposeCycle 1,.cycle 40,.cycle 20,.cycle
   20,.exposeCycle 1,.cycle 40,.cycle 21,.cycle 25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle
   23,.braid 0 0 0,.cycle 18,.cycle 22,.exposeCycle 1,.cycle 40,.cycle 19,.cycle 26,.exposeCycle
   1,.cycle 40,.cycle 15,.cycle 25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle 23,.braid 0 0 0,.cycle
   18,.cycle 27,.exposeCycle 1,.cycle 40,.cycle 14,.cycle 26,.exposeCycle 1,.cycle 40,.cycle
   15,.cycle 25,.exposeCycle 1,.cycle 40,.cycle 16,.cycle 21,.braid 0 0 0,.cycle 20,.cycle
   23,.exposeCycle 1,.cycle 40,.cycle 18,.cycle 24,.exposeCycle 1,.cycle 40,.cycle 17,.cycle
   19,.braid 0 0 0,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 40,.cycle 20,.cycle 22,.exposeCycle
   1,.cycle 40,.cycle 19,.cycle 23,.exposeCycle 1,.cycle 40,.cycle 18,.cycle 18,.exposeCycle
   1,.cycle 40,.cycle 23,.cycle 19,.exposeCycle 1,.cycle 40,.cycle 22,.cycle 20,.exposeCycle
   1,.cycle 40,.cycle 21,.cycle 21,.braid 0 0 0,.cycle 20,.cycle 17,.exposeCycle 1,.cycle 40,.cycle
   24,.cycle 18,.exposeCycle 1,.cycle 40,.cycle 23,.cycle 19,.braid 0 0 0,.cycle 22,.cycle
   21,.exposeCycle 1,.cycle 40,.cycle 20,.cycle 16,.exposeCycle 1,.cycle 40,.cycle 25,.cycle
   17,.exposeCycle 1,.cycle 40,.cycle 24,.cycle 18,.exposeCycle 1,.cycle 40,.cycle 23,.cycle
   19,.braid 0 0 0,.cycle 22,.cycle 15,.braid 0 0 0,.cycle 26,.cycle 14,.exposeCycle 1,.cycle
   40,.cycle 27,.cycle 17,.exposeCycle 1,.cycle 40,.cycle 24,.cycle 15,.braid 0 0 0,.cycle
   26,.cycle 18,.exposeCycle 1,.cycle 40,.cycle 23,.cycle 17,.exposeCycle 1,.cycle 40,.cycle
   24,.cycle 19,.exposeCycle 1,.cycle 40,.cycle 22,.cycle 18,.exposeCycle 1,.cycle 40,.cycle
   23,.cycle 13,.braid 0 0 0,.cycle 28,.cycle 15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle
   16,.exposeCycle 1,.cycle 40,.cycle 25,.cycle 17,.exposeCycle 1,.cycle 40,.cycle 24,.cycle
   12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle 11,.exposeCycle 1,.cycle 40,.cycle 30,.cycle
   10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle 13,.braid 0 0 0,.cycle 28,.cycle 12,.exposeCycle
   1,.cycle 40,.cycle 29,.cycle 15,.exposeCycle 1,.cycle 40,.cycle 26,.cycle 16,.exposeCycle
   1,.cycle 40,.cycle 25,.cycle 13,.braid 0 0 0,.cycle 28,.cycle 15,.exposeCycle 1,.cycle 40,.cycle
   26,.cycle 11,.braid 0 0 0,.cycle 30,.cycle 13,.exposeCycle 1,.cycle 40,.cycle 28,.cycle
   14,.exposeCycle 1,.cycle 40,.cycle 27,.cycle 9,.braid 0 0 0,.cycle 32,.cycle 8,.exposeCycle
   1,.cycle 40,.cycle 33,.cycle 7,.exposeCycle 1,.cycle 40,.cycle 34,.cycle 6,.exposeCycle 1,.cycle
   40,.cycle 35,.cycle 11,.exposeCycle 1,.cycle 40,.cycle 30,.cycle 9,.braid 0 0 0,.cycle 32,.cycle
   8,.exposeCycle 1,.cycle 40,.cycle 33,.cycle 12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle
   11,.exposeCycle 1,.cycle 40,.cycle 30,.cycle 9,.braid 0 0 0,.cycle 32,.cycle 13,.exposeCycle
   1,.cycle 40,.cycle 28,.cycle 12,.exposeCycle 1,.cycle 40,.cycle 29,.cycle 11,.exposeCycle
   1,.cycle 40,.cycle 30,.cycle 7,.braid 0 0 0,.cycle 34,.cycle 9,.exposeCycle 1,.cycle 40,.cycle
   32,.cycle 10,.exposeCycle 1,.cycle 40,.cycle 31,.cycle 5,.braid 0 0 0,.cycle 36,.cycle
   7,.exposeCycle 1,.cycle 40,.cycle 34,.cycle 8,.exposeCycle 1,.cycle 40,.cycle 33,.cycle
   9,.exposeCycle 1,.cycle 40,.cycle 32,.cycle 4,.cancel 0 0,.cycle 35,.cycle 3,.cancel 0 0,.cycle
   34,.cycle 2,.cancel 0 0,.cycle 33,.cycle 1,.cancel 0 0,.cycle 32,.cancel 0 0,.cycle 31,.insert 4
   .positive,.cycle 2,.cycle 32,.insert 3 .positive,.cycle 3,.cycle 33,.insert 2 .positive,.cycle
   4,.cycle 34,.insert 1 .positive,.cycle 5,.cycle 35,.insert 0 .positive,.cycle 6,.cycle 36,.cycle
   35,.exposeCycle 1,.cycle 40,.cycle 6,.cycle 34,.exposeCycle 1,.cycle 40,.cycle 7,.cycle
   33,.exposeCycle 1,.cycle 40,.cycle 8,.cycle 36,.exposeCycle 1,.cycle 40,.cycle 5,.cycle
   35,.exposeCycle 1,.cycle 40,.cycle 6,.cycle 34,.exposeCycle 1,.cycle 40,.cycle 7,.cycle
   37,.braid 0 0 0,.cycle 4,.cycle 39,.exposeCycle 1,.cycle 40,.cycle 2,.cycle 36,.exposeCycle
   1,.cycle 40,.cycle 5,.cycle 37,.braid 0 0 0,.cycle 4,.cycle 35,.braid 0 0 0,.cycle 6,.cycle
   37,.exposeCycle 1,.cycle 40,.cycle 4,.cycle 32,.cancel 0 0,.cycle 7,.cycle 31,.cancel 0 0,.cycle
   6,.cycle 30,.cancel 0 0,.cycle 5,.cycle 29,.cancel 0 0,.cycle 4,.cycle 23,.cancel 0 0,.cycle
   8,.cycle 22,.cancel 0 0,.cycle 7,.cycle 25,.insert 2 .positive,.cycle 6,.cycle 26,.insert 1
   .positive,.cycle 7,.cycle 24,.exposeCycle 1,.cycle 32,.cycle 9,.cycle 22,.braid 0 0 0,.cycle
   11,.cycle 24,.braid 0 0 0,.cycle 9,.cycle 23,.exposeCycle 1,.cycle 32,.cycle 10,.cycle
   18,.exposeCycle 1,.cycle 32,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 32,.cycle 14,.cycle
   20,.braid 0 0 0,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 32,.cycle 11,.cycle 17,.exposeCycle
   1,.cycle 32,.cycle 16,.cycle 18,.braid 0 0 0,.cycle 15,.cycle 20,.exposeCycle 1,.cycle 32,.cycle
   13,.cycle 21,.exposeCycle 1,.cycle 32,.cycle 12,.cycle 16,.exposeCycle 1,.cycle 32,.cycle
   17,.cycle 17,.exposeCycle 1,.cycle 32,.cycle 16,.cycle 18,.braid 0 0 0,.cycle 15,.cycle
   20,.exposeCycle 1,.cycle 32,.cycle 13,.cycle 15,.cancel 0 0,.cycle 16,.cycle 14,.cancel 0
   0,.cycle 15,.cycle 17,.insert 3 .positive,.cycle 14,.cycle 18,.insert 2 .positive,.cycle
   15,.cycle 19,.insert 1 .positive,.cycle 16,.cycle 20,.insert 0 .positive,.cycle 17,.cycle
   16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
   18,.braid 0 0 0,.cycle 19,.cycle 15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle 16,.braid 0 0
   0,.cycle 21,.cycle 18,.exposeCycle 1,.cycle 36,.cycle 19,.cycle 14,.braid 0 0 0,.cycle 23,.cycle
   16,.exposeCycle 1,.cycle 36,.cycle 21,.cycle 17,.exposeCycle 1,.cycle 36,.cycle 20,.cycle
   12,.braid 0 0 0,.cycle 25,.cycle 11,.exposeCycle 1,.cycle 36,.cycle 26,.cycle 14,.exposeCycle
   1,.cycle 36,.cycle 23,.cycle 12,.braid 0 0 0,.cycle 25,.cycle 15,.exposeCycle 1,.cycle 36,.cycle
   22,.cycle 14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 16,.exposeCycle 1,.cycle 36,.cycle
   21,.cycle 15,.exposeCycle 1,.cycle 36,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 27,.cycle
   12,.exposeCycle 1,.cycle 36,.cycle 25,.cycle 13,.exposeCycle 1,.cycle 36,.cycle 24,.cycle
   14,.exposeCycle 1,.cycle 36,.cycle 23,.cycle 9,.cancel 0 0,.cycle 26,.cycle 8,.cancel 0 0,.cycle
   25,.cycle 7,.cancel 0 0,.cycle 24,.cycle 9,.insert 2 .positive,.cycle 24,.cycle 10,.insert 1
   .positive,.cycle 25,.cycle 11,.insert 0 .positive,.cycle 26,.cycle 8,.exposeCycle 1,.cycle
   36,.cycle 29,.cycle 9,.braid 0 0 0,.cycle 28,.cycle 7,.braid 0 0 0,.cycle 30,.cycle
   9,.exposeCycle 1,.cycle 36,.cycle 28,.cycle 4,.cancel 0 0,.cycle 31,.cycle 3,.cancel 0 0,.cycle
   30,.cycle 2,.cancel 0 0,.cycle 29,.cycle 1,.cancel 0 0,.cycle 28,.cancel 0 0,.cycle 5,.braid 0 0
   0,.cycle 2], .trim 26 false, .fixed 4 [.cycle 1,.cycle 24,.cancel 0 0,.cycle 24,.insert 0
   .negative,.cycle 2,.cycle 25,.insert 1 .negative,.cycle 3,.cycle 26,.insert 2 .negative,.cycle
   4,.cycle 27,.insert 3 .negative,.cycle 5,.cycle 28,.cycle 24,.braid 0 0 0,.cycle 8,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle
   24,.braid 0 0 0,.cycle 8,.cycle 27,.cancel 0 0,.cycle 3,.cycle 26,.cancel 0 0,.cycle 2,.cycle
   26,.insert 3 .negative,.cycle 4,.cycle 22,.exposeCycle 1,.cycle 29,.cycle 8,.cycle 23,.braid 0 0
   0,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 9,.cycle 20,.exposeCycle 1,.cycle 29,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 29,.cycle 5,.cycle
   24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 21,.braid 0 0 0,.cycle 9,.cycle 23,.exposeCycle
   1,.cycle 29,.cycle 7,.cycle 19,.cancel 0 0,.cycle 9,.cycle 19,.insert 0 .negative,.cycle
   11,.cycle 20,.insert 1 .negative,.cycle 12,.cycle 21,.insert 2 .negative,.cycle 13,.cycle
   22,.insert 3 .negative,.cycle 14,.cycle 15,.braid 0 0 0,.cycle 21,.cycle 14,.exposeCycle
   1,.cycle 35,.cycle 22,.cycle 17,.exposeCycle 1,.cycle 35,.cycle 19,.cycle 15,.braid 0 0 0,.cycle
   21,.cycle 18,.cancel 0 0,.cycle 16,.cycle 17,.cancel 0 0,.cycle 15,.cycle 16,.cancel 0 0,.cycle
   14,.cycle 16,.insert 2 .negative,.cycle 16,.cycle 17,.insert 3 .negative,.cycle 17,.cycle
   13,.exposeCycle 1,.cycle 33,.cycle 21,.cycle 14,.braid 0 0 0,.cycle 20,.cycle 16,.exposeCycle
   1,.cycle 33,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 33,.cycle 22,.cycle 13,.exposeCycle
   1,.cycle 33,.cycle 21,.cycle 14,.braid 0 0 0,.cycle 20,.cycle 11,.exposeCycle 1,.cycle 33,.cycle
   23,.cycle 12,.braid 0 0 0,.cycle 22,.cycle 14,.exposeCycle 1,.cycle 33,.cycle 20,.cycle 6,.braid
   0 0 0,.cycle 28,.cycle 5,.exposeCycle 1,.cycle 33,.cycle 29,.cycle 4,.exposeCycle 1,.cycle
   33,.cycle 30,.cycle 8,.exposeCycle 1,.cycle 33,.cycle 26,.cycle 6,.braid 0 0 0,.cycle 28,.cycle
   5,.exposeCycle 1,.cycle 33,.cycle 29,.cycle 9,.exposeCycle 1,.cycle 33,.cycle 25,.cycle
   8,.exposeCycle 1,.cycle 33,.cycle 26,.cycle 6,.braid 0 0 0,.cycle 28,.cycle 10,.cancel 0
   0,.cycle 22,.cycle 9,.cancel 0 0,.cycle 21,.cycle 8,.cancel 0 0,.cycle 20,.cycle 3,.cancel 0
   0,.cycle 23,.cycle 2,.cancel 0 0,.cycle 22,.cycle 1,.cancel 0 0,.cycle 21,.cancel 0 0,.cycle
   20,.insert 0 .negative,.cycle 2,.cycle 21,.insert 1 .negative,.cycle 3,.cycle 22,.insert 2
   .negative,.cycle 4,.cycle 23,.insert 3 .negative,.cycle 5,.cycle 24,.cycle 23,.exposeCycle
   1,.cycle 27,.cycle 5,.cycle 22,.exposeCycle 1,.cycle 27,.cycle 6,.cycle 24,.exposeCycle 1,.cycle
   27,.cycle 4,.cycle 25,.braid 0 0 0,.cycle 3,.cycle 23,.braid 0 0 0,.cycle 5,.cycle
   25,.exposeCycle 1,.cycle 27,.cycle 3,.cycle 21,.exposeCycle 1,.cycle 27,.cycle 7,.cycle
   22,.exposeCycle 1,.cycle 27,.cycle 6,.cycle 23,.braid 0 0 0,.cycle 5,.cycle 18,.braid 0 0
   0,.cycle 10,.cycle 20,.cancel 0 0,.cycle 6,.cycle 19,.cancel 0 0,.cycle 5,.cycle 19,.insert 1
   .negative,.cycle 7,.cycle 20,.insert 2 .negative,.cycle 8,.cycle 21,.insert 3 .negative,.cycle
   9,.cycle 13,.braid 0 0 0,.cycle 17,.cycle 12,.exposeCycle 1,.cycle 29,.cycle 18,.cycle
   11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle
   13,.braid 0 0 0,.cycle 17,.cycle 12,.exposeCycle 1,.cycle 29,.cycle 18,.cycle 16,.exposeCycle
   1,.cycle 29,.cycle 14,.cycle 15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle 13,.braid 0 0 0,.cycle
   17,.cycle 17,.cancel 0 0,.cycle 11,.cycle 16,.cancel 0 0,.cycle 10,.cycle 15,.cancel 0 0,.cycle
   9,.cycle 14,.cancel 0 0,.cycle 8,.cycle 14,.insert 3 .negative,.cycle 10,.cycle 10,.exposeCycle
   1,.cycle 23,.cycle 14,.cycle 9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 11,.exposeCycle
   1,.cycle 23,.cycle 13,.cycle 12,.braid 0 0 0,.cycle 12,.cycle 10,.braid 0 0 0,.cycle 14,.cycle
   12,.exposeCycle 1,.cycle 23,.cycle 12,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle
   9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 10,.braid 0 0 0,.cycle 14,.cycle 7,.braid 0 0
   0,.cycle 17,.cycle 9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 10,.exposeCycle 1,.cycle
   23,.cycle 14,.cycle 6,.exposeCycle 1,.cycle 23,.cycle 18,.cycle 7,.braid 0 0 0,.cycle 17,.cycle
   9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle 5,.braid 0 0 0,.cycle 19,.cycle 7,.exposeCycle
   1,.cycle 23,.cycle 17,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 4,.exposeCycle 1,.cycle
   23,.cycle 20,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle 6,.braid 0 0 0,.cycle 18,.cycle
   3,.cancel 0 0,.cycle 19,.cycle 2,.cancel 0 0,.cycle 18,.cycle 1,.cancel 0 0,.cycle 17,.cancel 0
   0], .fixed 4 [.cycle 8,.cycle 1,.braid 0 0 0,.cycle 15,.exposeCycle 1,.cycle 15,.cycle
   3,.exposeCycle 1,.cycle 15,.cycle 13,.cycle 1,.braid 0 0 0,.cycle 15,.cycle 3,.braid 0 0
   0,.cycle 13,.cycle 5,.cancel 0 0,.cycle 9,.cycle 4,.cancel 0 0,.cycle 8,.cycle 2,.exposeCycle
   1,.cycle 11,.cycle 10,.braid 0 0 0]]

private def shortenings23242 : ShorteningTable 5 :=
  [([p 0,m 1,p 0,m 1,p 4,m 3,m 3,m 3,p 2,p 1,p 4,m 3,p 2], path23242_0),
   ([p 0,m 1,p 0,m 1,m 3,m 3,m 4,p 3,p 2,p 1,m 4,m 3,p 2], path23242_1),
   ([p 0,m 1,p 0,m 1,p 3,p 3,p 4,m 3,m 2,p 1,p 4,m 3,m 2], path23242_2),
   ([p 0,m 1,p 0,m 1,m 3,m 3,m 3,p 2,p 1,p 4,m 3,p 2,p 4], path23242_3),
   ([p 0,m 1,p 0,m 1,p 4,m 3,p 2,p 1,p 4,m 3,m 3,m 3,p 2], path23242_4),
   ([p 0,m 1,p 0,m 1,m 4,m 3,p 2,p 1,m 3,m 3,m 4,p 3,p 2], path23242_4),
   ([p 0,m 1,p 0,m 1,m 3,p 2,p 1,p 4,m 3,m 3,m 3,p 2,p 4], path23242_5),
   ([p 0,m 1,p 0,m 1,m 3,p 2,p 1,m 3,m 3,m 4,p 3,p 2,m 4], path23242_5),
   ([p 0,m 1,p 0,m 1,m 3,m 3,p 2,p 1,p 4,m 3,p 2,p 4,m 3], path23242_4),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,p 4,m 3,p 4,p 3,m 2,p 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,p 3,p 4,m 3,p 4,m 3,p 2,m 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,m 4,p 3,m 4,m 3,p 2,m 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,p 4,m 3,m 3,m 3,p 2,p 4,m 3], path23242_6),
   ([p 0,m 1,p 0,m 1,m 2,p 1,p 3,p 3,p 4,m 3,m 2,p 4,m 3], path23242_7),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,m 3,m 4,p 3,p 2,m 4,m 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,p 3,m 4,m 3,m 3,p 2,m 3,m 4], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,m 3,m 3,p 2,p 4,m 3,p 4], path23242_6),
   ([p 0,m 1,p 0,m 1,m 3,p 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3], path23242_5),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,m 4,p 3,p 2,m 4,p 3,p 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,p 3,p 3,p 2,m 4,p 3,m 4,m 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,p 4,m 3,p 2,p 4,m 3,m 3,m 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 4,m 3,p 2,m 3,m 3,m 4,p 3], path23242_6),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,p 2,p 4,m 3,m 3,m 3,p 4], path23242_6)]

private theorem shortenings23242_checked : checkShorteningTable shortenings23242 = true := by
  decide +kernel

def finish23242 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings23242 w

theorem finish23242_sound (w : BraidWord 5) (accepted : finish23242 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings23242 shortenings23242_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
