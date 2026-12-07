import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path24232_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 5, .braid 1 1 1, .cycle 2, .braid 1 1 1, .cycle 4, .braid 0 0 5, .cycle 7,
   .braid 0 0 0, .cycle 8, .cancel 0 4]]

private def path24232_1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 5, .braid 0 0 0], .flype 12 2 3
   false, .fixed 5 [.braid 0 0 0, .cycle 11, .cancel 0 1]]

private def path24232_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 7,.cycle 2,.insert 3 .positive,.cycle 13,.braid 0 0 0, .cycle 6,.cycle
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
   1,.cycle 30,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.braid 0 0 0,.cycle
   14,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 14,.exposeCycle 1,.cycle 30,.cycle
   17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.braid 0 0 0,.cycle 15,.cycle
   18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle
   14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 17,.exposeCycle
   1,.cycle 30,.cycle 14,.cycle 12,.exposeCycle 1,.cycle 30,.cycle 19,.cycle 13,.braid 0 0 0,.cycle
   18,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle
   15,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.braid 0 0 0,.cycle 17,.cycle
   10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle
   12,.braid 0 0 0,.cycle 19,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 9,.exposeCycle
   1,.cycle 30,.cycle 22,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 11,.exposeCycle
   1,.cycle 30,.cycle 20,.cycle 12,.braid 0 0 0,.cycle 19,.cycle 8,.cancel 0 0,.cycle 21,.cycle
   12,.insert 3 .positive,.cycle 19,.cycle 13,.insert 2 .positive,.cycle 20,.cycle 14,.insert 1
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
   .negative,.cycle 4,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 23,.braid 0 0 0,.cycle
   8,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 26,.exposeCycle 1,.cycle 30,.cycle 5,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.braid 0 0 0,.cycle 9,.cycle 24,.exposeCycle
   1,.cycle 30,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 20,.exposeCycle 1,.cycle
   30,.cycle 11,.cycle 21,.braid 0 0 0,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle
   24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle
   20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 21,.braid 0 0 0,.cycle 10,.cycle 23,.exposeCycle
   1,.cycle 30,.cycle 8,.cycle 18,.braid 0 0 0,.cycle 13,.cycle 20,.exposeCycle 1,.cycle 30,.cycle
   11,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 22,.exposeCycle 1,.cycle 30,.cycle
   9,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 18,.braid 0 0 0,.cycle 13,.cycle
   20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle
   16,.braid 0 0 0,.cycle 15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 19,.exposeCycle
   1,.cycle 30,.cycle 12,.cycle 20,.exposeCycle 1,.cycle 30,.cycle 11,.cycle 11,.braid 0 0 0,.cycle
   20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 9,.exposeCycle 1,.cycle 30,.cycle
   22,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 11,.braid 0 0 0,.cycle 20,.cycle
   10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle
   13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 11,.braid 0 0 0,.cycle 20,.cycle 15,.cancel 0
   0,.cycle 14,.cycle 14,.cancel 0 0,.cycle 13,.cycle 13,.cancel 0 0,.cycle 12,.cycle 12,.cancel 0
   0,.cycle 11,.cycle 12,.insert 3 .negative,.cycle 13,.cycle 13,.insert 4 .negative,.cycle
   14,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19,.cycle 9,.exposeCycle 1,.cycle 26,.cycle
   18,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 11,.braid 0 0 0,.cycle 16,.cycle
   7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 26,.cycle 19,.cycle
   9,.exposeCycle 1,.cycle 26,.cycle 18,.cycle 10,.braid 0 0 0,.cycle 17,.cycle 6,.exposeCycle
   1,.cycle 26,.cycle 21,.cycle 7,.exposeCycle 1,.cycle 26,.cycle 20,.cycle 8,.braid 0 0 0,.cycle
   19,.cycle 10,.exposeCycle 1,.cycle 26,.cycle 17,.cycle 5,.exposeCycle 1,.cycle 26,.cycle
   22,.cycle 6,.exposeCycle 1,.cycle 26,.cycle 21,.cycle 7,.exposeCycle 1,.cycle 26,.cycle
   20,.cycle 8,.braid 0 0 0,.cycle 19,.cycle 4,.cancel 0 0,.cycle 21,.cycle 3,.cancel 0 0,.cycle
   20,.cycle 2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0, .cycle 2,.insert 3
   .negative,.cycle 17, .cycle 3,.cancel 0 0, .cycle 14,.braid 0 0 0, .cycle 17,.insert 4
   .positive,.cycle 2,.cycle 18,.insert 3 .positive,.cycle 3,.cycle 19,.insert 2 .positive,.cycle
   4,.cycle 20,.insert 1 .positive,.cycle 5,.cycle 21,.insert 0 .positive,.cycle 6,.cycle 22,.cycle
   21,.cancel 0 0,.cycle 4,.cycle 25,.insert 3 .positive,.cycle 2,.cycle 26,.insert 2
   .positive,.cycle 3,.cycle 27,.insert 1 .positive,.cycle 4,.cycle 24,.exposeCycle 1,.cycle
   30,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 23,.exposeCycle 1,.cycle
   30,.cycle 8,.cycle 21,.braid 0 0 0,.cycle 10,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 25,.braid 0
   0 0,.cycle 6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 22,.exposeCycle 1,.cycle
   30,.cycle 9,.cycle 23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 18,.exposeCycle 1,.cycle
   30,.cycle 13,.cycle 19,.exposeCycle 1,.cycle 30,.cycle 12,.cycle 20,.braid 0 0 0,.cycle
   11,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 17,.exposeCycle 1,.cycle 30,.cycle
   14,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 19,.braid 0 0 0,.cycle 12,.cycle
   21,.exposeCycle 1,.cycle 30,.cycle 10,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle
   17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 18,.braid 0 0 0,.cycle 13,.cycle 20,.exposeCycle
   1,.cycle 30,.cycle 11,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.braid 0 0 0,.cycle
   15,.cycle 18,.exposeCycle 1,.cycle 30,.cycle 13,.cycle 19,.exposeCycle 1,.cycle 30,.cycle
   12,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 30,.cycle
   16,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle 17,.braid 0 0 0,.cycle 14,.cycle
   13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle
   15,.braid 0 0 0,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 12,.exposeCycle
   1,.cycle 30,.cycle 19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 14,.exposeCycle
   1,.cycle 30,.cycle 17,.cycle 15,.braid 0 0 0,.cycle 16,.cycle 11,.cancel 0 0,.cycle 18,.cycle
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
   1,.cycle 23,.cycle 7,.cycle 18,.braid 0 0 0,.cycle 6,.cycle 20,.exposeCycle 1,.cycle 23,.cycle
   4,.cycle 16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 7,.cycle
   19,.exposeCycle 1,.cycle 23,.cycle 5,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle
   16,.braid 0 0 0,.cycle 8,.cycle 18,.exposeCycle 1,.cycle 23,.cycle 6,.cycle 14,.exposeCycle
   1,.cycle 23,.cycle 10,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle 16,.braid 0 0 0,.cycle
   8,.cycle 13,.braid 0 0 0,.cycle 11,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle
   16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle 12,.exposeCycle 1,.cycle 23,.cycle 12,.cycle
   13,.braid 0 0 0,.cycle 11,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle 11,.braid 0 0
   0,.cycle 13,.cycle 13,.exposeCycle 1,.cycle 23,.cycle 11,.cycle 14,.exposeCycle 1,.cycle
   23,.cycle 10,.cycle 6,.braid 0 0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle
   4,.exposeCycle 1,.cycle 23,.cycle 20,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 6,.braid
   0 0 0,.cycle 18,.cycle 5,.exposeCycle 1,.cycle 23,.cycle 19,.cycle 9,.exposeCycle 1,.cycle
   23,.cycle 15,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 6,.braid 0 0 0,.cycle 18,.cycle
   10,.cancel 0 0,.cycle 12,.cycle 9,.cancel 0 0,.cycle 11,.cycle 8,.cancel 0 0,.cycle 10,.cycle
   7,.cancel 0 0,.cycle 9,.cycle 7,.insert 3 .negative,.cycle 11,.cycle 3,.cancel 0 0,.cycle
   13,.cycle 2,.cancel 0 0,.cycle 12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]]

private def path24232_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 4, .braid 3 3 3, .cycle 7, .braid 0 0 4], .exchange 1 8 false, .fixed 5 [.braid
   0 0 0, .cycle 8, .cancel 0 4]]

private def path24232_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 4, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .exposeCycle 1, .braid 0 0
   8], .trim 1 true]

private def shortenings24232 : ShorteningTable 5 :=
  [([p 0,m 1,p 0,m 1,p 2,p 1,p 3,p 4,m 3,p 2,m 1,p 4,m 3], path24232_0),
   ([p 0,m 1,p 0,m 1,p 2,p 1,m 3,p 2,m 1,p 4,m 3,p 4,p 3], path24232_1),
   ([p 0,m 1,p 0,p 2,m 1,m 1,m 1,m 3,p 4,m 3,p 2,p 4,p 3], path24232_2),
   ([p 0,m 1,p 0,m 2,m 1,m 1,m 1,p 3,p 4,m 3,p 2,p 4,m 3], path24232_3),
   ([p 0,m 1,p 0,p 2,m 1,m 1,m 1,p 3,p 4,m 3,m 2,p 4,m 3], path24232_3),
   ([p 0,m 1,p 0,m 1,m 1,p 2,p 1,p 3,p 4,m 3,p 2,p 4,m 3], path24232_4),
   ([p 0,m 1,p 0,m 1,m 1,p 2,p 1,m 3,p 2,p 4,m 3,p 4,p 3], path24232_4)]

private theorem shortenings24232_checked : checkShorteningTable shortenings24232 = true := by
  decide +kernel

def finish24232 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings24232 w

theorem finish24232_sound (w : BraidWord 5) (accepted : finish24232 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings24232 shortenings24232_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
